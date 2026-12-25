use v5.36;
use strict;
use warnings;

my $loops_src = join("\n", map {
    "    for my \$i (0 .. \$n) { \$sum += \$i }"
} 1 .. 200);

my $run_sub = eval "sub (\$n) {\n    my \$sum = 0;\n$loops_src\n    return \$sum;\n}";
die "Failed to build e_cold_loops sub: $@" unless ref($run_sub) eq 'CODE';

{
    name  => 'e_cold_oneshot_loops',
    setup => sub { return 500; },
    run   => $run_sub,
};
