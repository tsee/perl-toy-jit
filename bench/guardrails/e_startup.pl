use v5.36;
use strict;
use warnings;

{
    name  => 'e_cold_startup',
    setup => sub { return 1; },
    run   => sub ($x) { return $x; },
};
