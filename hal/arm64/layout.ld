ENTRY(_start)

PHDRS
{
  text PT_LOAD FLAGS(5);
  rodata PT_LOAD FLAGS(4);
}

SECTIONS
{
  . = 0x1000;

  .text : ALIGN(4096) {
    *(.text.boot)
    *(.text.vectors)
    *(.text.kernel)
  } :text

  .rodata : ALIGN(4096) {
    *(.rodata.ops)
    *(.rodata.boot)
    *(.rodata.tools)
    *(.rodata.mcpdocs)
    *(.rodata.site)
    *(.rodata.program)
  } :rodata

  image_data_end = .;           /* the last byte of the payload that tools/pe_efi.py packages */
  . = ALIGN(4096);
  image_end = .;

  /DISCARD/ : {
    *(.comment)
    *(.note*)
    *(.eh_frame*)
  }
}
