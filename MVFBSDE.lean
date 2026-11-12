/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Acceptance.AppendixA

/-!
# A posteriori error estimates for fully coupled McKean–Vlasov FBSDEs

The root of the library for the paper of Reisinger, Stockinger and Zhang, *A posteriori error
estimates for fully coupled McKean–Vlasov forward-backward SDEs*, IMA J. Numer. Anal. 44 (2024),
2323–2369 (arXiv:2007.07731).

`MVFBSDE.PaperSpec` holds the statements, one closed proposition for each clause of a claim of
the paper; `MVFBSDE.Acceptance` holds a theorem for each proposition that is proved, with that
proposition as its type.
-/
