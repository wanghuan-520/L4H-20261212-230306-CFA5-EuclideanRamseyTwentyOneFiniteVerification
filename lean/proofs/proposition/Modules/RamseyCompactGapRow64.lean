import RamseyGapRepresentatives

private def compactRow64Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .byReference 14 1 245,
  .byReference 228 17 42,
  .byReference 29 2 246,
  .byReference 96 7 43,
  .byReference 208 15 247,
  .rejected 9 11 1,
  .byReference 188 15 248,
  .byReference 68 5 44,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 0 2 1,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 8 0
]

private theorem compactRow64Part0Valid : compactGapChunkValid ramseyRepresentatives 64 0 compactRow64Part0 = true := by
  decide +kernel

private def compactRow64Part32 : List CompactGapCertificate := [
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 2 4 1,
  .rejected 3 5 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 5 2,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 3 2,
  .rejected 6 7 0
]

private theorem compactRow64Part32Valid : compactGapChunkValid ramseyRepresentatives 64 32 compactRow64Part32 = true := by
  decide +kernel

private def compactRow64Part64 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 3 5 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 3 7 3,
  .rejected 5 7 0,
  .rejected 6 7 0,
  .byReference 205 14 249,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 3 8 2,
  .byReference 15 1 250
]

private theorem compactRow64Part64Valid : compactGapChunkValid ramseyRepresentatives 64 64 compactRow64Part64 = true := by
  decide +kernel

private def compactRow64Part96 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .byReference 15 1 251,
  .byReference 72 5 252,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 6 2,
  .rejected 8 10 1,
  .rejected 7 9 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0
]

private theorem compactRow64Part96Valid : compactGapChunkValid ramseyRepresentatives 64 96 compactRow64Part96 = true := by
  decide +kernel

private def compactRow64Part128 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 9 6,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0
]

private theorem compactRow64Part128Valid : compactGapChunkValid ramseyRepresentatives 64 128 compactRow64Part128 = true := by
  decide +kernel

private def compactRow64Part160 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 2 9 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 2 1,
  .rejected 0 2 1,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0
]

private theorem compactRow64Part160Valid : compactGapChunkValid ramseyRepresentatives 64 160 compactRow64Part160 = true := by
  decide +kernel

private def compactRow64Part192 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 7 9 0,
  .rejected 8 10 0,
  .rejected 0 6 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .byReference 72 5 252,
  .byReference 15 1 251,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 4 5 0
]

private theorem compactRow64Part192Valid : compactGapChunkValid ramseyRepresentatives 64 192 compactRow64Part192 = true := by
  decide +kernel

private def compactRow64Part224 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .byReference 15 1 250,
  .rejected 3 8 3,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 8 10 1,
  .byReference 205 14 249,
  .rejected 6 7 0,
  .rejected 5 7 1,
  .rejected 3 7 3,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 3 5 1,
  .rejected 0 3 1,
  .rejected 8 9 0
]

private theorem compactRow64Part224Valid : compactGapChunkValid ramseyRepresentatives 64 224 compactRow64Part224 = true := by
  decide +kernel

private def compactRow64Part256 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 3 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 2 5 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 3 5 1,
  .rejected 2 4 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 7 8 0
]

private theorem compactRow64Part256Valid : compactGapChunkValid ramseyRepresentatives 64 256 compactRow64Part256 = true := by
  decide +kernel

private def compactRow64Part288 : List CompactGapCertificate := [
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .byReference 68 5 44,
  .byReference 188 15 248,
  .rejected 9 11 0,
  .byReference 208 15 247,
  .byReference 96 7 43,
  .byReference 29 2 246,
  .byReference 228 17 42,
  .byReference 14 1 245,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0
]

private theorem compactRow64Part288Valid : compactGapChunkValid ramseyRepresentatives 64 288 compactRow64Part288 = true := by
  decide +kernel

def ramseyCompactGapRow64 : List CompactGapCertificate :=
  compactRow64Part0 ++ compactRow64Part32 ++ compactRow64Part64 ++ compactRow64Part96 ++ compactRow64Part128 ++ compactRow64Part160 ++ compactRow64Part192 ++ compactRow64Part224 ++ compactRow64Part256 ++ compactRow64Part288

theorem ramseyCompactGapRow64Valid : compactGapRowValid ramseyRepresentatives 64 ramseyCompactGapRow64 = true := by
  unfold ramseyCompactGapRow64
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine compactGapChunk_append compactRow64Part0Valid ?_
  refine compactGapChunk_append compactRow64Part32Valid ?_
  refine compactGapChunk_append compactRow64Part64Valid ?_
  refine compactGapChunk_append compactRow64Part96Valid ?_
  refine compactGapChunk_append compactRow64Part128Valid ?_
  refine compactGapChunk_append compactRow64Part160Valid ?_
  refine compactGapChunk_append compactRow64Part192Valid ?_
  refine compactGapChunk_append compactRow64Part224Valid ?_
  refine compactGapChunk_append compactRow64Part256Valid ?_
  exact compactRow64Part288Valid
