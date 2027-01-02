package Perl::JIT;

our $VERSION = '0.001';

{
    my $loaded;
    if (!defined(&DynaLoader::dl_error) && defined(&DynaLoader::boot_DynaLoader)) {
        DynaLoader::boot_DynaLoader('DynaLoader');
    }
    if (defined &DynaLoader::dl_load_file) {
        my $ext = $^O eq 'darwin' ? 'bundle'
                : $^O eq 'MSWin32' ? 'dll'
                : 'so';
        for my $dir (@INC) {
            next if !defined($dir) || ref($dir);
            my $lib = "$dir/auto/Perl/JIT/JIT.$ext";
            if (-f $lib) {
                my $libref = DynaLoader::dl_load_file($lib, 0);
                if ($libref) {
                    my $sym = DynaLoader::dl_find_symbol($libref, 'boot_Perl__JIT');
                    if ($sym) {
                        my $boot = DynaLoader::dl_install_xsub(
                            'Perl::JIT::bootstrap', $sym, $lib
                        );
                        push(@DynaLoader::dl_librefs, $libref);
                        push(@DynaLoader::dl_modules, 'Perl::JIT');
                        push(@DynaLoader::dl_shared_objects, $lib);
                        $boot->('Perl::JIT', $VERSION);
                        $loaded = 1;
                        last;
                    }
                }
            }
        }
    }
    if (!$loaded) {
        require XSLoader;
        XSLoader::load('Perl::JIT', $VERSION);
    }
}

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
