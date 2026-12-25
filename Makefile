EE_BIN = browser.elf
IRX = dev9 netman smap usbd kbd
EE_OBJS = main.o duktape.o $(IRX:%=%_irx.o)
EE_LIBS = -ldebug -lkbd -lpad -lpatches -lwolfssl -ldma -lnetman -lps2ip -lm
EE_INCS += -I$(PS2SDK)/ports/include
EE_LDFLAGS += -L$(PS2SDK)/ports/lib

all: $(EE_BIN)

dev9_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/ps2dev9.irx $@ dev9_irx

netman_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/netman.irx $@ netman_irx

smap_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/smap.irx $@ smap_irx

usbd_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/usbd.irx $@ usbd_irx

kbd_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/ps2kbd.irx $@ kbd_irx

include $(PS2SDK)/samples/Makefile.pref
include $(PS2SDK)/samples/Makefile.eeglobal
