#!/usr/bin/perl
# update the grid from the sorted list in README.md and
# crosscheck with the tests if it is stable (x), not yet implemented () or still
# broken (.).

use strict;
use utf8;
use feature 'unicode_strings';
binmode(STDOUT, ":utf8");

open my $in, '<:utf8', 'README.md' or die "$! README.md";
my @c1 = qw(vec str arr deq list slst pqu que stk bvec btst span strv ivec hive);
my @c2 = qw(set map uset umap fset fmap swiss hmap);
my @c = (@c1, @c2);
my %long = (
  vec => 'vector',
  str => 'string',
  arr => 'array',
  deq => 'deque',
  list => 'list',
  slst => 'forward_list',
  set => 'set',
  map => 'map',
  uset => 'unordered_set',
  umap => 'unordered_map',
  pqu => 'priority_queue',
  que => 'queue',
  stk => 'stack',
  bvec => 'bvector',
  btst => 'btree_set',
  span => 'span',
  strv => 'strv',
  fset => 'flat_set',
  fmap => 'flat_map',
  ivec => 'inplace_vector',
  hive => 'hive',
  swiss => 'swisstable',
  hmap => 'hashmap',
);
# per-column display width (cells use one leading space + content)
my %W = map { $_ => length($_) < 4 ? 4 : length($_) } @c;
# containers whose default methods differ from the classic set
my %no_common = (
  span => [qw(init_from equal)],
  strv => [qw(init_from)],
);
my $m = {};

my (@methods, @n);


# check all tests for its status
sub status {
  my ($c,$f) = @_;
  open my $in, '<', $f or die "$! $f";
  my ($status, %seen);
  my $has_foreach = 0;
  while (<$in>) {
    if (/^#define FOREACH_METH/) {
      $has_foreach = 1;
      $status = '✓';
    }
    elsif (/^#define FOREACH_DEBUG/) {
      $status = 'x';
    }
    #elsif (/^#define GENERATE_ENUM/) {
    #  close $in;
    #  return;
    #}
    elsif (/^\s+TEST\((\w+)\)/) {
      my $n = $1;
      my $l = lc $n;
      next if $n eq 'SELF';
      warn "overwrite undefined $c.$l -" if $m->{$l}->{$c} eq '-';
      $m->{$l}->{$c} = $status;
    }
    elsif (/^\s+case TEST_(\w+):/) {
      my $l = lc $1;
      warn "seen undefined $c.$l -" if exists $m->{$l} and $m->{$l}->{$c} eq '-';
      $seen{$l}++;
    }
  }
  close $in;
  # no FOREACH_* enumeration (plain .c regression test): the %impl table
  # below carries this container's status instead.
  return unless $has_foreach;
  # NB: $m is keyed by method, so this matches nothing; kept without
  # autovivifying a bogus `$c` grid row.
  my @keys = exists $m->{$c} ? keys %{$m->{$c}} : ();
  foreach (@keys) {
    # check if the test case is defined or not
    next if $m->{$_}->{$c} eq '✓';
    next if $m->{$_}->{$c} eq '-';
    if (!exists $seen{$_}) {
      warn "No test yet for $c.$_ \n" if $m->{$_}->{$c} eq 'x';
      $m->{$_}->{$c} = '';
    }
  }
}

for (keys %long) {
  my $f = "tests/func/test_" . $long{$_} . ".cc";
  $f = "tests/func/test_" . $long{$_} . ".c" unless -e $f;
  die "no $f $!" unless -e $f;
  status($_,$f);
}

# add common methods, untested per se
for my $c (@c) {
  for my $meth (qw(init init_from free equal size max_size empty)) {
    next if grep { $_ eq $meth } @{$no_common{$c} || []};
    $m->{$meth}->{$c} = '✓';
  }
}
$m->{compare}->{str} = '✓';
$m->{key_compare}->{str} = '✓';
$m->{erase_node}->{list} = '✓';
$m->{erase_node}->{set} = '✓';
for my $c (qw(vec str arr deq list slst set map uset umap
              btst fset fmap ivec hive swiss hmap)) {
  for (qw(begin end next foreach ref)) {
    $m->{$_}->{$c} = '✓';
  }
  $m->{inserter}->{$c} = $m->{copy_if}->{$c};
}
# contiguous/bidirectional iterators without next/ref
for my $c (qw(span)) {
  for (qw(begin end foreach)) {
    $m->{$_}->{$c} = '✓';
  }
}
for my $c (qw(vec str arr deq list slst set map)) {
  for (qw(advance distance range foreach_range foreach_n foreach_n_range)) {
    $m->{$_}->{$c} = '✓';
  }
  $m->{distance_range}->{$c} = $m->{lower_bound_range}->{$c};
  # union tests copy_range
  if ($c ne 'set' and $c ne 'map') {
    $m->{copy_range}->{$c} = $m->{union}->{$c};
  }
  if ($c =~ /list/) {
    $m->{iter_swap}->{$c} = $m->{shuffle}->{$c};
  } else {
    $m->{iter_swap}->{$c} = $m->{reverse}->{$c};
  }
}
for my $c (qw(ivec)) {
  for (qw(advance advance_end distance range)) {
    $m->{$_}->{$c} = '✓';
  }
}
for my $c (qw(uset umap swiss hmap)) {
  for (qw(load_factor max_load_factor)) {
    $m->{$_}->{$c} = '✓';
  }
  # no bucket interface on the open-addressing tables
  if ($c eq 'swiss' or $c eq 'hmap') {
    for (qw(max_bucket_count bucket_count bucket_size)) {
      $m->{$_}->{$c} = '-' if exists $m->{$_};
    }
  }
  # undefined iter methods
  for (qw(advance advance_end distance distance_range range foreach_range foreach_n foreach_n_range)) {
    $m->{$_}->{$c} = '-' if exists $m->{$_};
  }
}

# std methods of the FOREACH_* containers which are implemented, but not
# enumerated as TEST(): ✓ if the STL-differential test calls them, x if not.
my %extra = (
  vec  => { at => '✓', front => '✓', back => '✓', data => 'x', capacity => 'x' },
  str  => { at => '✓', front => '✓', back => '✓', data => '✓', capacity => 'x',
            assign_range => 'x', erase_if => 'x' },
  arr  => { at => '✓', front => '✓', back => '✓', data => 'x' },
  deq  => { at => '✓', front => '✓', back => '✓' },
  list => { front => '✓', back => '✓' },
  slst => { front => '✓', resize => 'x', erase_if => 'x' },
  pqu  => { copy => '✓' },
  que  => { front => '✓', back => '✓', copy => '✓' },
  stk  => { copy => '✓' },
  # inherited from set.h / algorithm.h
  map  => { insert_range => 'x', merge => 'x', lower_bound => 'x', upper_bound => 'x' },
);
for my $c (keys %extra) {
  while (my ($meth, $st) = each %{$extra{$c}}) {
    $m->{$meth}->{$c} ||= $st;
  }
}

# Containers without a FOREACH_* STL-differential test (plain .c
# regression tests, or fixed-name headers like bvec/strv): status
# derived from the methods implemented in ctl/<long>.h, and whether
# tests/func/test_<long>.[cc] exercises them. Refresh by hand when
# adding methods. Keys not matching a grid row are ignored.
my %impl = (
  bvec => [qw(init init_from free copy equal size max_size empty at front back begin end next ref advance distance range capacity reserve shrink_to_fit set push_back pop_back emplace_back insert insert_range emplace erase erase_if resize assign assign_range swap clear)],
  btst => [qw(init init_from free copy equal size empty begin end next ref at back front insert insert_range emplace emplace_hint extract merge erase erase_if find contains count lower_bound upper_bound equal_range clear swap)],
  span => [qw(init empty at back front begin end data)],
  strv => [qw(init empty size at back front begin end data find compare equal substr rfind find_first_of find_last_of find_first_not_of find_last_not_of swap copy)],
  fset => [qw(init free copy equal size empty begin end next ref contains count erase erase_if find insert insert_range emplace emplace_hint extract replace clear swap lower_bound upper_bound equal_range)],
  fmap => [qw(init free copy equal size empty begin end next ref at contains count erase erase_if find insert insert_range emplace emplace_hint extract replace clear swap lower_bound upper_bound equal_range insert_or_assign insert_or_assign_found)],
  ivec => [qw(init init_from free copy equal size max_size empty begin end next ref advance advance_end distance range at back front data capacity reserve shrink_to_fit push_back pop_back insert insert_index insert_range emplace erase erase_index erase_range resize assign assign_range clear sort find remove_if erase_if emplace_back swap try_push_back)],
  hive => [qw(init init_from free copy equal size max_size empty begin end next ref contains count insert insert_range erase erase_it emplace emplace_hint find clear remove_if erase_if capacity reserve shrink_to_fit assign assign_range splice unique sort swap)],
  swiss => [qw(init init_from free equal size empty max_size begin end next ref foreach find contains insert insert_range insert_or_assign emplace emplace_hint extract merge erase erase_if at clear copy assign swap count equal_range load_factor max_load_factor rehash reserve)],
  hmap => [qw(init init_with init_from free equal size empty max_size begin end next ref foreach find contains insert insert_range insert_or_assign emplace emplace_hint extract merge erase erase_if at clear copy assign swap count equal_range load_factor max_load_factor rehash reserve)],
);
my %tested = (
  bvec => [qw(init init_from free copy equal size max_size empty at front back begin end next ref advance distance range capacity reserve shrink_to_fit set push_back pop_back emplace_back insert insert_range emplace erase erase_if resize assign assign_range swap clear)],
  btst => [qw(init init_from free copy equal size empty begin end next ref at back front insert insert_range emplace emplace_hint extract merge erase erase_if find contains count lower_bound upper_bound equal_range clear swap)],
  span => [qw(init empty at back front begin end data)],
  strv => [qw(init empty size at back front begin end data find compare equal substr rfind find_first_of find_last_of find_first_not_of find_last_not_of swap copy)],
  fset => [qw(init free copy equal size empty begin end next ref contains count erase find insert insert_range emplace_hint extract replace lower_bound upper_bound equal_range)],
  fmap => [qw(init free size empty begin end next ref at contains count erase find insert insert_range emplace_hint extract replace lower_bound upper_bound equal_range insert_or_assign insert_or_assign_found)],
  ivec => [qw(init init_from free copy equal size max_size empty begin end next ref at back front data capacity reserve shrink_to_fit push_back pop_back insert insert_index insert_range emplace erase erase_index erase_range resize assign assign_range clear sort find remove_if erase_if emplace_back swap try_push_back)],
  hive => [qw(init init_from free copy equal size max_size empty begin end next ref contains count insert insert_range erase erase_it emplace emplace_hint find clear remove_if erase_if capacity reserve shrink_to_fit assign assign_range splice unique sort swap)],
  swiss => [qw(init init_from free equal size empty max_size begin end next ref foreach find contains insert insert_range insert_or_assign emplace emplace_hint extract merge erase erase_if at clear copy assign swap count equal_range load_factor max_load_factor reserve)],
  hmap => [qw(init init_from free equal size empty max_size begin end next ref foreach find contains insert insert_range insert_or_assign emplace emplace_hint extract merge erase erase_if at clear copy assign swap count equal_range load_factor max_load_factor reserve)],
);
for my $c (keys %impl) {
  my %t = map { $_ => 1 } @{$tested{$c}};
  for my $meth (@{$impl{$c}}) {
    $m->{$meth}->{$c} = $t{$meth} ? '✓' : 'x';
  }
}
# cells for the new containers on rows they don't implement stay blank
for my $c (keys %impl) {
  for my $row (grep { ref $m->{$_} eq 'HASH' } keys %$m) {
    $m->{$row}->{$c} = '' unless defined $m->{$row}->{$c};
  }
}

# C++ std member functions (plus the non-member erase_if and the
# ctor/dtor/operator== equivalents) per container, restricted to rows
# in this grid. A blank cell for one of these is a really missing method;
# a blank cell for anything else (CTL extensions, free algorithms,
# methods the std container doesn't have) is marked '-' unsupported.
my @lifetime = qw(init init_from free copy equal);
my @vec_std = (@lifetime, qw(assign assign_range at front back data begin end
  empty size max_size reserve capacity shrink_to_fit clear insert insert_range
  emplace erase push_back emplace_back pop_back resize swap erase_if));
my @set_std = (@lifetime, qw(begin end empty size max_size clear insert
  insert_range emplace emplace_hint erase swap extract merge count find
  contains equal_range lower_bound upper_bound erase_if));
my @uset_std = (@lifetime, qw(begin end empty size max_size clear insert
  insert_range emplace emplace_hint erase swap extract merge count find
  contains equal_range load_factor max_load_factor rehash reserve erase_if));
my @fset_std = (@lifetime, qw(begin end empty size max_size emplace
  emplace_hint insert insert_range extract replace erase swap clear find
  count contains lower_bound upper_bound equal_range erase_if));
my %std = (
  vec  => [@vec_std],
  str  => [(grep { !/^emplace/ } @vec_std), qw(append c_str compare replace
    substr find rfind find_first_of find_first_not_of find_last_of
    find_last_not_of)],
  arr  => [@lifetime, qw(at front back data begin end empty size max_size
    fill swap)],
  deq  => [@lifetime, qw(assign assign_range at front back begin end empty
    size max_size shrink_to_fit clear insert insert_range emplace erase
    push_back emplace_back pop_back push_front emplace_front pop_front resize
    swap erase_if)],
  list => [@lifetime, qw(assign assign_range front back begin end empty size
    max_size clear insert insert_range emplace erase push_back emplace_back
    pop_back push_front emplace_front pop_front resize swap merge splice
    remove remove_if reverse unique sort erase_if)],
  slst => [@lifetime, qw(assign assign_range front begin end empty max_size
    clear insert_after erase_after push_front emplace_front pop_front resize
    swap merge splice_after remove remove_if reverse unique sort erase_if)],
  pqu  => [@lifetime, qw(top empty size push emplace pop swap)],
  que  => [@lifetime, qw(front back empty size push emplace pop swap)],
  stk  => [@lifetime, qw(top empty size push emplace pop swap)],
  # vector<bool>: no data()
  bvec => [grep { $_ ne 'data' } @vec_std],
  btst => [@set_std],
  span => [qw(begin end front back at data size empty)],
  strv => [qw(init equal begin end at front back data size max_size empty
    swap copy substr compare find rfind find_first_of find_last_of
    find_first_not_of find_last_not_of)],
  ivec => [@vec_std, qw(try_push_back)],
  hive => [@lifetime, qw(assign assign_range begin end empty size max_size
    capacity reserve shrink_to_fit insert insert_range emplace emplace_hint
    erase swap clear splice unique sort erase_if)],
  set  => [@set_std],
  map  => [@set_std, qw(at insert_or_assign)],
  uset => [@uset_std],
  umap => [@uset_std, qw(at insert_or_assign)],
  fset => [@fset_std],
  fmap => [@fset_std, qw(at insert_or_assign)],
  swiss => [@uset_std, qw(at insert_or_assign)],
  hmap => [@uset_std, qw(at insert_or_assign)],
);
for my $c (@c) {
  my %is_std = map { $_ => 1 } @{$std{$c}};
  for my $row (keys %$m) {
    next if $m->{$row}->{$c} or $is_std{$row};
    $m->{$row}->{$c} = '-';
  }
}

# layout:
#   5 space for the col
my $M = 31; # longest method name

my ($countok, $countm);


sub print_table {
  my (@cols) = @_;
  my $s = "|" . ' ' x ($M + 2);
  for (@cols) {
    $s .= sprintf("|%-*s ", $W{$_}, $_);
  }
  $s .= "|\n";
  printf $s;
  push @n, $s;
  my $s = "|" . '-' x ($M + 2);
  for (@cols) {
    $s .= "|" . '-' x $W{$_} . ' ';
  }
  $s .= "|\n";
  printf $s;
  push @n, $s;
  for (@methods) {
    my $L = $M - length($_);
    my $s = sprintf("|`%s`%s", $_, ' ' x $L);
    for my $c (@cols) {
      my $x = $m->{$_}->{$c};
      $countok++ if $x eq '✓';
      $x = '' unless $x;
      $s .= sprintf "| %-*s ", $W{$c} - 1, $x;
    }
    $countm++ if $s =~ /✓/;
    $s .= "|\n";
    printf $s;
    push @n, $s;
    if (/^(key_compare|range|lexicographical_compare)$/) {
      my $s = "|" . '-' x ($M + 2);
      for (@cols) {
        $s .= "|" . '-' x $W{$_} . ' ';
      }
      $s .= "|\n";
      printf $s;
      push @n, $s;
      my $s = "|" . ' ' x ($M + 2);
      for (@cols) {
        $s .= sprintf("|%-*s ", $W{$_}, $_);
      }
      $s .= "|\n";
      printf $s;
      push @n, $s;
      my $s = "|" . '-' x ($M + 2);
      for (@cols) {
        $s .= "|" . '-' x $W{$_} . ' ';
      }
      $s .= "|\n";
      printf $s;
      push @n, $s;
    }
  }
  my $s = "|" . '-' x ($M + 2);
  for (@cols) {
    $s .= "|" . '-' x $W{$_} . ' ';
  }
  $s .= "|\n";
  printf $s;
  push @n, $s;
}

# print grid
@methods = sort keys %$m;
print_table(@c1);
push @n, "\n";
print "\n";
print_table(@c2);
push @n, "\n";
print "\n";

sub update {
  my $found = 0;
  open my $in, '<:utf8', 'README.md' or die "$! README.md";
  open my $out, '>:utf8', 'README.md.tmp' or die "$! README.md.tmp";
  while (<$in>) {
    if (/We have \d* methods in \d* stable variants/) {
      s{We have \d* methods in \d* stable variants}
       {We have $countm methods in $countok stable variants};
    }
    if (!$found and /^\|\s+\|vec\s+\|str\s+\|arr\s+\|deq/) {
      $found = 1;
      for (@n) {
        s/ +$//;
        print $out $_;
      }
      @n = ();
      next;
    }
    if ($found) {
      if (/^## Differences/) {
        $found = 0;
      } else {
        next;
      }
    }
    print $out $_;
  }
  close $in;
  close $out;
  system("mv README.md.tmp README.md");
  system("./update-index.pl");
}

update();
