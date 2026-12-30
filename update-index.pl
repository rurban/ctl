#!/usr/bin/perl

open my $in, '<', 'README.md' or die "$! README.md";
my $outfn = 'docs/index.md';
open my $out, '>', "$outfn.tmp" or die "$! $outfn.tmp";
my $prev = '';
while (<$in>) {
  # links
  s {docs/images/} {images/}g;
  s {\(docs/} {\(}g;
  # grid
  if ($prev eq "\n" and /^\|\s+\|(vec|set)\s+\|/) {
    print $out "```\n";
  } elsif ($prev =~ /^\|-/ and $_ eq "\n") {
    print $out "```\n";
  }
  print $out $_;
  $prev = $_;
}
close $in;
close $out;
if (system "diff $outfn $outfn.tmp") {
  system "mv $outfn.tmp $outfn";
} else {
  system "rm $outfn.tmp";
}

