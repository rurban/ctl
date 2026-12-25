#!/usr/bin/env perl
# Verify coverage: which public container methods are called in tests/verify/*.c.
# Methods come from api.lst (make api.lst), without _-prefixed and _N helpers, plus the
# non-template bvector.h, strv.h, string.h and u8string.h functions, which api.lst lacks.
# A method of header H counts as verified when a verify test calls it through
# a container prefix instantiating H (e.g. stack_int_push_back covers deque.h
# push_back). algorithm.h and numeric.h methods count for any container.
# Usage: perl tests/verify/coverage.pl [-v] [-md] [--min=PCT]
#   -v: list unverified methods, -md: markdown table,
#   --min=PCT: exit 1 when the total coverage is below PCT percent,
#   --exclude=a,b: ignore tests/verify/a.c, b.c (cases that don't finish,
#   e.g. timing out), so only methods actually verified are counted.
use strict;
use warnings;

my $verbose = grep { $_ eq '-v' } @ARGV;
my $md      = grep { $_ eq '-md' } @ARGV;
my ($min)   = map { /^--min=(\d+(?:\.\d+)?)$/ ? $1 : () } @ARGV;
my %exclude = map { ("tests/verify/$_.c" => 1) }
              map { /^--exclude=(.*)$/ ? split(/[,\s]+/, $1) : () } @ARGV;

# header => container prefixes (regex) whose calls can reach its methods
my %prefixes = (
    'vector.h'         => [qw(vec str pqu fset fmap fmmap fmset)],
    'string.h'         => [qw(str)],
    'array.h'          => ['arr\d+'],
    'deque.h'          => [qw(deq stack queue)],
    'list.h'           => [qw(list)],
    'forward_list.h'   => [qw(slist)],
    'priority_queue.h' => [qw(pqu)],
    'set.h'            => [qw(set map)],
    'map.h'            => [qw(map)],
    'unordered_set.h'  => [qw(uset umap)],
    'unordered_map.h'  => [qw(umap)],
    'flat_set.h'       => [qw(fset fmap fmmap fmset)],
    'flat_map.h'       => [qw(fmap)],
    'btree_set.h'      => [qw(btset)],
    'bvector.h'        => [qw(bvec)],
    'inplace_vector.h' => ['inplace_vec\d+'],
    'hive.h'           => [qw(hive)],
    'span.h'           => [qw(span)],
    'strv.h'           => [qw(strv)],
    'u8string.h'       => [qw(u8str)],
    'u8ident.h'        => [qw(u8id)],
    'swisstable.h'     => [qw(swiss)],
    'hashmap.h'        => [qw(hmap)],
    'algorithm.h'      => ['\w+?'],
    'numeric.h'        => ['\w+?'],
);

my %methods;    # header => { method => 1 }
open my $api, '<', 'api.lst' or die "api.lst: $! (run make api.lst)\n";
while (<$api>) {
    next unless /^ctl\/([\w.]+): (\w+) /;
    next if substr($2, 0, 1) eq "_" or $2 =~ /_\d+$/;    # helpers, rb-tree cases
    $methods{$1}{$2} = 1;
}
close $api;
for (['bvector.h', 'bvec'], ['strv.h', 'strv'], ['string.h', 'str'], ['u8string.h', 'u8str'], ['u8ident.h', 'u8id']) {
    my ($h, $p) = @$_;
    open my $fh, '<', "ctl/$h" or die "ctl/$h: $!\n";
    while (<$fh>) {
        $methods{$h}{$1} = 1 if /^static inline [^(]*\b${p}_([a-z]\w*)\s*\(/ && substr($1, 0, 1) ne '_';
    }
    close $fh;
}

# all identifiers called in the verify tests
my %ids;
for my $f (grep { !$exclude{$_} } glob 'tests/verify/*.c') {
    open my $fh, '<', $f or die "$f: $!\n";
    local $/;
    my $src = <$fh>;
    $src =~ s{/\*.*?\*/}{}gs;
    $src =~ s{//[^\n]*}{}g;
    $ids{$1} = 1 while $src =~ /\b([a-z]\w*)\s*\(/g;
}

my %covered;    # header => { method => 1 }
for my $h (keys %prefixes) {
    next unless $methods{$h};
    my $re = join '|', @{ $prefixes{$h} };
    for my $id (keys %ids) {
        next unless $id =~ /^(?:$re)_(\w+)$/;
        my @parts = split /_/, $1;
        for my $i (0 .. $#parts) {    # skip the T part, any length
            my $m = join '_', @parts[$i .. $#parts];
            $covered{$h}{$m} = 1 if $methods{$h}{$m};
        }
    }
}

my ($tc, $tt) = (0, 0);
my @rows;
for my $h (sort keys %methods) {
    my $total = keys %{ $methods{$h} };
    my $cov   = keys %{ $covered{$h} || {} };
    $tc += $cov;
    $tt += $total;
    push @rows, [$h, $cov, $total, 100 * $cov / $total];
}
if ($md) {
    my $fmt = "| %-18s | %8s | %7s | %7s |\n";
    printf $fmt, 'header', 'verified', 'public', '%';
    print "|--------------------|---------:|--------:|--------:|\n";
    printf $fmt, "`$_->[0]`", $_->[1], $_->[2], sprintf('%.0f%%', $_->[3])
        for sort { $a->[3] <=> $b->[3] or $a->[0] cmp $b->[0] } @rows;
    printf $fmt, '**total**', "**$tc**", "**$tt**", sprintf('**%.1f%%**', 100 * $tc / $tt);
}
else {
    printf "%-18s %4d/%-4d %5.1f%%\n", @$_ for sort { $a->[3] <=> $b->[3] } @rows;
    printf "%-18s %4d/%-4d %5.1f%%\n", 'total', $tc, $tt, 100 * $tc / $tt;
}
if ($verbose) {
    for my $h (sort keys %methods) {
        my @miss = sort grep { !$covered{$h}{$_} } keys %{ $methods{$h} };
        print "$h: @miss\n" if @miss;
    }
}
if (defined $min && 100 * $tc / $tt < $min) {
    printf STDERR "verify coverage %.1f%% is below the minimum %s%%\n", 100 * $tc / $tt, $min;
    exit 1;
}
