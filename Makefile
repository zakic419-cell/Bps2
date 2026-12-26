EE_BIN = browser.elf
IRX = dev9 netman smap usbd kbd iomanx filexio bdm fatfs usbmass audsrv
EE_OBJS = main.o convert.o duktape.o $(IRX:%=%_irx.o)
EE_LIBS = -lavformat -lavcodec -lswscale -lswresample -lavutil -lfileXio -ldebug -lkbd -lpad -laudsrv -lpatches -lwolfssl -lgraph -ldma -lnetman -lps2ip libwebpdec.a -lm
EE_INCS += -Iffmpeg/out/include -Ilibwebp -Ilibwebp/src
WEBP_OBJS = $(patsubst %.c,%.o,$(wildcard libwebp/src/dec/*.c libwebp/src/dsp/*.c libwebp/src/utils/*.c))
EE_INCS += -I$(PS2SDK)/ports/include
EE_LDFLAGS += -Lffmpeg/out/lib
EE_LDFLAGS += -L$(PS2SDK)/ports/lib

all: $(EE_BIN)

$(EE_BIN): libwebpdec.a

libwebpdec.a: $(WEBP_OBJS)
	$(EE_AR) rcs $@ $^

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

iomanx_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/iomanX.irx $@ iomanx_irx

filexio_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/fileXio.irx $@ filexio_irx

bdm_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/bdm.irx $@ bdm_irx

fatfs_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/bdmfs_fatfs.irx $@ fatfs_irx

usbmass_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/usbmass_bd.irx $@ usbmass_irx

audsrv_irx.c:
	$(PS2SDK)/bin/bin2c $(PS2SDK)/iop/irx/audsrv.irx $@ audsrv_irx

include $(PS2SDK)/samples/Makefile.pref
include $(PS2SDK)/samples/Makefile.eeglobal
