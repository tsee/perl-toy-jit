use v5.36;
use strict;
use warnings;

use File::Basename qw(dirname);
use File::Spec;
use JSON::PP ();

{
    name  => 'd_json_pp_decode',
    setup => sub {
        my $dir  = dirname(File::Spec->rel2abs(__FILE__));
        my $path = File::Spec->catfile($dir, File::Spec->updir(), 'fixtures', 'api_payload.json');
        open my $fh, '<', $path or die "Cannot read $path: $!";
        my $raw = do { local $/; <$fh> };
        close $fh;
        return $raw;
    },
    run => sub ($raw) {
        my $data        = JSON::PP::decode_json($raw);
        my $users       = $data->{users} // [];
        my $n_users     = scalar(@$users);
        my $n_orders    = 0;
        my $total_cents = 0;
        for my $u (@$users) {
            my $orders = $u->{orders} // [];
            $n_orders += scalar(@$orders);
            for my $o (@$orders) {
                $total_cents += $o->{cents} // 0;
            }
        }
        return "$n_users:$n_orders:$total_cents";
    },
};
