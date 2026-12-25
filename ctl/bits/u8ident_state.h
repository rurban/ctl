/* The state of libu8ident, which is global: shared by <ctl/u8string.h> with
   CTL_U8STR_LIBU8IDENT and <ctl/u8ident.h>, one for the whole program.
   SPDX-License-Identifier: MIT */

#ifndef __CTL_U8IDENT_STATE_H__
#define __CTL_U8IDENT_STATE_H__

#if defined _WIN32 || defined __CYGWIN__
# define CTL_U8IDENT_STATE __declspec(selectany)
#else
# define CTL_U8IDENT_STATE __attribute__((weak))
#endif

// The enum u8id_norm libu8ident was initialized with, -1 if not yet.
CTL_U8IDENT_STATE int ctl_u8ident_norm_ = -1;
// The profile set by <ctl/u8ident.h>. 0 if not yet, negative if u8string
// initialized libu8ident since, which reset the profile, options and contexts.
CTL_U8IDENT_STATE int ctl_u8ident_profile_ = 0;

#undef CTL_U8IDENT_STATE

#endif
