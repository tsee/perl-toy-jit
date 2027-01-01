use v5.36;
use strict;
use warnings;

# Realistic Mojo::Headers / Mojo::JSON::Pointer / whitespace-normalization
# string transformation kernel exercising ASCII OP_TRANS, OP_TRANSR, and OP_SUBST.

sub norm_header {
    my $name = shift;
    $name =~ tr/A-Z_/a-z-/;
    return $name;
}

sub unescape_pointer {
    my $seg = shift;
    $seg =~ s/~1/\//g;
    $seg =~ s/~0/~/g;
    return $seg;
}

sub trim_ws {
    my $s = shift;
    $s =~ s/^\s+//;
    $s =~ s/\s+$//;
    return $s;
}

{
    name  => 'c_string_transforms',
    setup => sub {
        my @headers = (
            'Content_Type', 'X_Forwarded_For', 'Accept_Encoding',
            'Cache_Control', 'X_Request_Id', 'Authorization',
            'User_Agent', 'Content_Length', 'Accept_Language', 'X_Custom_Token',
        ) x 40;
        my @pointers = (
            'users', 'a~1b', 'meta~0data', 'items~10~1name',
            'config~1db~0primary', 'plain_segment', 'x~1y~1z', 'status',
        ) x 50;
        my @lines = (
            "  hello   world  \n",
            "\talpha\t\tbeta\tgamma  ",
            "no_whitespace_here",
            "   leading_only",
            "trailing_only   \t",
            "  a   b   c   d  ",
        ) x 60;
        return { headers => \@headers, pointers => \@pointers, lines => \@lines };
    },
    run => sub ($state) {
        my $headers  = $state->{headers};
        my $pointers = $state->{pointers};
        my $lines    = $state->{lines};
        my $total = 0;

        for (my $r = 0; $r < 12; $r++) {
            for my $h (@$headers) {
                my $n = norm_header($h);
                $total += length($n);
            }
            for my $p (@$pointers) {
                my $u = unescape_pointer($p);
                $total += length($u);
            }
            for my $l (@$lines) {
                my $t = trim_ws($l);
                $t =~ s/[ \t]+/ /g;
                $total += length($t);
            }
        }
        return $total;
    },
};
