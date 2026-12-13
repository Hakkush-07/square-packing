# An explicit output directory takes precedence for isolated builds.
unless ($out_dir || grep { /^--?(?:outdir|output-directory)=/ } @ARGV) {
    $out_dir = '../.build/papers';
    $out2_dir = '.';
    @out2_exts = ('pdf');
}
