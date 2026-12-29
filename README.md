# Bps2: a web browser for the PS2

A real web browser that runs on a PlayStation 2 as an ELF file.

## Features

- HTTPS over Ethernet, using wolfSSL
- HTML 4.01 and CSS
- JavaScript, using the Duktape engine
- Images: JPEG, PNG, WebP and animated GIFs
- Audio: MP3, WAV, FLAC and OGG Vorbis
- Video: MPEG and 3GP playback
- Forms, cookies and page history
- Search from the address bar
- Downloads, bookmarks and find on page
- Opens local HTML files from USB storage
- Built-in FTP server
- USB keyboard and mouse, plus the controller
- Text size options and a 480p mode

## How to run

1. Download the ELF from the Releases page.
2. Plug an Ethernet cable into your PS2.
3. Launch the ELF with ps2client, or from a USB stick.
4. Type a URL or search words and press Enter.

## Controls

- F1 or START: settings
- F2: text size
- F3: history
- F4: FTP server
- F5: click
- F6: download
- F7: new address
- F8: back
- F9: reload or stop
- F10: bookmarks
- F11: downloads
- F12: USB files
- Ctrl+F or R3: find
- Triangle: on-screen keyboard

## Screenshots

```
![Home page](screenshots/home.jpg)
![Search](screenshots/search.jpg)
![Downloading a video](screenshots/download.jpg)
![Playing the video](screenshots/video.jpg)
![Wikipedia](screenshots/wikipedia.jpg)
```

## Known issues

- Some sites fail with secure connection errors.
- JavaScript is limited, so modern sites may miss buttons.
- The clock resets if the CMOS battery is dead.

## Built with

PS2SDK, wolfSSL, Duktape, stb\_image, libwebp, minimp3, dr\_wav, dr\_flac, stb\_vorbis, pl\_mpeg.

## License

Copyright (c) 2026 Zakaria. All rights reserved. Free for personal, non-commercial use. Do not copy, redistribute, sell or modify without written permission.
