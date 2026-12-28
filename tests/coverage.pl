#!/usr/bin/perl
# Line and function coverage of ctl/*.h by the tests/func tests.
# Needs the tests built with GCOV=1 and run: see make coverage.
#
#   perl tests/coverage.pl [-v] [-l] [-md] [--min=PERCENT] [--lcov=FILE] [HEADER.h...] [GCDA...]
#
# A header line is instantiated once per type and test. It counts as covered
# if any instantiation in any test executed it; likewise a function.
#   -v     list the functions which were never called
#   -l     list the lines which were never executed
#   -md    print a markdown table
#   --min  exit 1 if the total line coverage is below PERCENT
#   --lcov write these line and function counts as an lcov tracefile, for codecov
#   HEADER.h  only these headers, e.g. vector.h bits/integral.h
#
# Vendored third-party headers, of which the CTL uses only a part, are not
# counted unless named: bits/wyhash.h, bits/o1hash.h.
#
# Lines which cannot be reached by a test, as a failed allocation, are
# excluded with the lcov markers in a comment: LCOV_EXCL_LINE for that line,
# LCOV_EXCL_START ... LCOV_EXCL_STOP for a block.
use strict;
use warnings;

my ($verbose, $md, $min, $lines, $lcov) = (0, 0, 0, 0, '');
my (@gcda, %only);
my %vendored = map { $_ => 1 } qw(bits/wyhash.h bits/o1hash.h);
for (@ARGV) {
    if    ($_ eq '-v')            { $verbose = 1 }
    elsif ($_ eq '-l')            { $lines = 1 }
    elsif (/^(?:ctl\/)?((?:bits\/)?[\w-]+\.h)$/) { $only{$1} = 1 }
    elsif ($_ eq '-md')           { $md = 1 }
    elsif (/^--min=([\d.]+)$/)    { $min = $1 }
    elsif (/^--lcov=(.+)$/)       { $lcov = $1 }
    elsif (/^-/)                  { die "usage: $0 [-v] [-l] [-md] [--min=PERCENT] [--lcov=FILE] [HEADER.h...] [GCDA...]\n" }
    else                          { push @gcda, $_ }
}
@gcda = sort glob "tests/func/*.gcda" unless @gcda;
die "No tests/func/*.gcda. Run: make coverage\n" unless @gcda;

my $json;
for my $mod (qw(Cpanel::JSON::XS JSON::XS JSON::PP)) {
    if (eval "require $mod; 1") { $json = $mod->new; last }
}
my $gcov = $ENV{GCOV} || 'gcov';

my (%line, %func);    # header => line => hits; header => "line name" => hits
for my $gcda (@gcda) {
    open my $fh, '-|', $gcov, '--json-format', '--stdout', $gcda
        or die "$gcov: $!\n";
    local $/;
    my $out = <$fh>;
    close $fh;
    next unless defined $out && length $out;
    # one JSON document per data file
    for my $doc (split /(?<=\})\n(?=\{)/, $out) {
        my $d = eval { $json->decode($doc) } or next;
        for my $f (@{ $d->{files} }) {
            next unless $f->{file} =~ m{(?:^|/)ctl/((?:bits/)?[\w-]+\.h)$};
            my $h = $1;
            next if %only ? !$only{$h} : $vendored{$h};
            for my $l (@{ $f->{lines} }) {
                $line{$h}{ $l->{line_number} } += $l->{count};
            }
            for my $fn (@{ $f->{functions} }) {
                # the same template function under its type-specific names
                $func{$h}{ $fn->{start_line} }{hits} += $fn->{execution_count};
                $func{$h}{ $fn->{start_line} }{end} = $fn->{end_line};
                $func{$h}{ $fn->{start_line} }{name} //= $fn->{demangled_name} // $fn->{name};
            }
        }
    }
}
die "No coverage data for ctl/*.h\n" unless %line;

# the excluded lines
for my $h (keys %line) {
    open my $fh, '<', "ctl/$h" or next;
    my $excl = 0;
    while (<$fh>) {
        $excl = 1 if /LCOV_EXCL_START/;
        delete $line{$h}{$.} if $excl || /LCOV_EXCL_LINE/;
        $excl = 0 if /LCOV_EXCL_STOP/;
    }
    close $fh;
    # a function with only excluded lines
    for my $s (keys %{ $func{$h} || {} }) {
        my $fn = $func{$h}{$s};
        delete $func{$h}{$s}
            unless grep { $_ >= $s && $_ <= $fn->{end} } keys %{ $line{$h} };
    }
}

my @rows;
my ($tl, $tlc, $tf, $tfc) = (0, 0, 0, 0);
my %missed;
for my $h (keys %line) {
    my $l  = keys %{ $line{$h} };
    my $lc = grep { $_ > 0 } values %{ $line{$h} };
    my $fs = $func{$h} || {};
    my $f  = keys %$fs;
    my $fc = grep { $_->{hits} > 0 } values %$fs;
    $missed{$h} = [ map { "$h:$_ $fs->{$_}{name}" }
                    grep { !$fs->{$_}{hits} } sort { $a <=> $b } keys %$fs ];
    push @rows, [ $h, $lc, $l, $fc, $f ];
    $tl += $l; $tlc += $lc; $tf += $f; $tfc += $fc;
}
sub pct { $_[1] ? 100 * $_[0] / $_[1] : 100 }
@rows = sort { pct(@$a[1,2]) <=> pct(@$b[1,2]) or $a->[0] cmp $b->[0] } @rows;

if ($md) {
    print "| header                | lines         |       % | functions   |       % |\n";
    print "|:----------------------|--------------:|--------:|------------:|--------:|\n";
    printf "| %-21s | %5d / %5d | %6.1f%% | %4d / %4d | %6.1f%% |\n",
        "`$_->[0]`", @$_[1,2], pct(@$_[1,2]), @$_[3,4], pct(@$_[3,4]) for @rows;
    printf "| %-21s | %5d / %5d | %6.1f%% | %4d / %4d | %6.1f%% |\n",
        "**total**", $tlc, $tl, pct($tlc, $tl), $tfc, $tf, pct($tfc, $tf);
} else {
    printf "%-22s %13s %7s %11s %7s\n", "header", "lines", "%", "functions", "%";
    printf "%-22s %5d / %5d %6.1f%% %4d / %4d %6.1f%%\n",
        $_->[0], @$_[1,2], pct(@$_[1,2]), @$_[3,4], pct(@$_[3,4]) for @rows;
    printf "%-22s %5d / %5d %6.1f%% %4d / %4d %6.1f%%\n",
        "total", $tlc, $tl, pct($tlc, $tl), $tfc, $tf, pct($tfc, $tf);
}
if ($lines) {
    for my $r (@rows) {
        my $h = $r->[0];
        my @miss = sort { $a <=> $b } grep { !$line{$h}{$_} } keys %{ $line{$h} };
        my @ranges;
        while (@miss) {
            my $s = my $e = shift @miss;
            $e = shift @miss while @miss && $miss[0] == $e + 1;
            push @ranges, $s == $e ? $s : "$s-$e";
        }
        print "not executed: $h: @ranges\n" if @ranges;
    }
}
if ($verbose) {
    for my $r (@rows) {
        my $m = $missed{ $r->[0] };
        print "never called: $_\n" for @$m;
    }
}
if ($lcov) {
    open my $out, '>', $lcov or die "$lcov: $!\n";
    for my $h (sort keys %line) {
        print $out "SF:ctl/$h\n";
        my $fs = $func{$h} || {};
        for my $s (sort { $a <=> $b } keys %$fs) {
            print $out "FN:$s,$fs->{$s}{name}\nFNDA:$fs->{$s}{hits},$fs->{$s}{name}\n";
        }
        print $out "DA:$_,$line{$h}{$_}\n" for sort { $a <=> $b } keys %{ $line{$h} };
        print $out "end_of_record\n";
    }
    close $out;
}
if (pct($tlc, $tl) < $min) {
    printf STDERR "line coverage %.1f%% is below the minimum of %s%%\n", pct($tlc, $tl), $min;
    exit 1;
}
