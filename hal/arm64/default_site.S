// The volume that a new machine starts with: of the site that a build was given, or empty. The default pages are in the program (bare/site.bfc).
.section .rodata.site,"a"
.balign 16
.global default_cow_begin, default_cow_end
default_cow_begin:
    .incbin "site.img"
default_cow_end:
