package Perl::JIT;
use strict;
use warnings;

our $VERSION = '0.001';

require XSLoader;
XSLoader::load('Perl::JIT', $VERSION);

1;

__END__

=head1 NAME

Perl::JIT - Incremental pure-C XS JIT compiler for Perl 5

=head1 SYNOPSIS

  use Perl::JIT;
  
  if (Perl::JIT::is_enabled()) {
      ...
  }
  
  Perl::JIT::disable();

=head1 DESCRIPTION

C<Perl::JIT> is an experimental incremental JIT compiler for Perl 5 shipped as
a pure-C XS module without requiring a core fork.

=cut
