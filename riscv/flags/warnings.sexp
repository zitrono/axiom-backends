; The one warnings flags file (P5.4): every rocq.theory stanza includes it, so every library compiles with `-w +all`, warnings being errors. A stanza of its own flags field without it
; would override the env's and is a defect. No exception is named: a warning is fixed at its cause (item p0 removed the three exceptions that only
; the cut libraries needed; a library that needs one again names its cause here).
(-w +all)
