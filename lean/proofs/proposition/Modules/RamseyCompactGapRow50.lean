import RamseyGapRepresentatives

private def compactRow50Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .byReference 11 1 23,
  .byReference 12 1 134,
  .byReference 82 7 24,
  .byReference 164 15 135,
  .byReference 58 5 25,
  .byReference 518 45 136,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .byReference 12 1 137,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 0 2 0
]

private theorem compactRow50Part0Valid : compactGapChunkValid ramseyRepresentatives 50 0 compactRow50Part0 = true := by
  decide +kernel

private def compactRow50Part32 : List CompactGapCertificate := [
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 2 3 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 4 7 2,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .byReference 119 10 138,
  .rejected 4 13 5,
  .rejected 6 7 0,
  .rejected 0 14 1,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 0 2 1
]

private theorem compactRow50Part32Valid : compactGapChunkValid ramseyRepresentatives 50 32 compactRow50Part32 = true := by
  decide +kernel

private def compactRow50Part64 : List CompactGapCertificate := [
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 3 6 2,
  .byReference 54 5 26,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .byReference 12 1 27,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 7 8 0
]

private theorem compactRow50Part64Valid : compactGapChunkValid ramseyRepresentatives 50 64 compactRow50Part64 = true := by
  decide +kernel

private def compactRow50Part96 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 3 8 2,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0
]

private theorem compactRow50Part96Valid : compactGapChunkValid ramseyRepresentatives 50 96 compactRow50Part96 = true := by
  decide +kernel

private def compactRow50Part128 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 3 8 3,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 0 1 0
]

private theorem compactRow50Part128Valid : compactGapChunkValid ramseyRepresentatives 50 128 compactRow50Part128 = true := by
  decide +kernel

private def compactRow50Part160 : List CompactGapCertificate := [
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .byReference 12 1 27,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .byReference 54 5 26,
  .rejected 3 6 1,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 8 10 1,
  .rejected 0 14 6,
  .rejected 6 7 0
]

private theorem compactRow50Part160Valid : compactGapChunkValid ramseyRepresentatives 50 160 compactRow50Part160 = true := by
  decide +kernel

private def compactRow50Part192 : List CompactGapCertificate := [
  .rejected 4 13 4,
  .byReference 119 10 138,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 4 7 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 2 3 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 8 9 0
]

private theorem compactRow50Part192Valid : compactGapChunkValid ramseyRepresentatives 50 192 compactRow50Part192 = true := by
  decide +kernel

private def compactRow50Part224 : List CompactGapCertificate := [
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .byReference 12 1 137,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .byReference 518 45 136,
  .byReference 58 5 25,
  .byReference 164 15 135,
  .byReference 82 7 24,
  .byReference 12 1 134,
  .byReference 11 1 23,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0
]

private theorem compactRow50Part224Valid : compactGapChunkValid ramseyRepresentatives 50 224 compactRow50Part224 = true := by
  decide +kernel

def ramseyCompactGapRow50 : List CompactGapCertificate :=
  compactRow50Part0 ++ compactRow50Part32 ++ compactRow50Part64 ++ compactRow50Part96 ++ compactRow50Part128 ++ compactRow50Part160 ++ compactRow50Part192 ++ compactRow50Part224

theorem ramseyCompactGapRow50Valid : compactGapRowValid ramseyRepresentatives 50 ramseyCompactGapRow50 = true := by
  unfold ramseyCompactGapRow50
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow50Part0Valid ?_
  refine compactGapChunk_append compactRow50Part32Valid ?_
  refine compactGapChunk_append compactRow50Part64Valid ?_
  refine compactGapChunk_append compactRow50Part96Valid ?_
  refine compactGapChunk_append compactRow50Part128Valid ?_
  refine compactGapChunk_append compactRow50Part160Valid ?_
  refine compactGapChunk_append compactRow50Part192Valid ?_
  exact compactRow50Part224Valid
