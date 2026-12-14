import RamseyGapRepresentatives

private def compactRow48Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .byReference 10 1 22,
  .rejected 5 7 1,
  .byReference 72 7 43,
  .byReference 54 5 121,
  .byReference 48 5 9,
  .byReference 51 5 44,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 2 4 1
]

private theorem compactRow48Part0Valid : compactGapChunkValid ramseyRepresentatives 48 0 compactRow48Part0 = true := by
  decide +kernel

private def compactRow48Part32 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 2 5 2,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 10 2,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 3 4 0
]

private theorem compactRow48Part32Valid : compactGapChunkValid ramseyRepresentatives 48 32 compactRow48Part32 = true := by
  decide +kernel

private def compactRow48Part64 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .byReference 51 5 122,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 4 1,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0
]

private theorem compactRow48Part64Valid : compactGapChunkValid ramseyRepresentatives 48 64 compactRow48Part64 = true := by
  decide +kernel

private def compactRow48Part96 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 2 1,
  .byReference 54 5 123,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .byReference 54 5 123,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 5 6 0
]

private theorem compactRow48Part96Valid : compactGapChunkValid ramseyRepresentatives 48 96 compactRow48Part96 = true := by
  decide +kernel

private def compactRow48Part128 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 4 5 0
]

private theorem compactRow48Part128Valid : compactGapChunkValid ramseyRepresentatives 48 128 compactRow48Part128 = true := by
  decide +kernel

private def compactRow48Part160 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 0 4 1,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .byReference 51 5 122,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 7 9 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 3 10 5,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0
]

private theorem compactRow48Part160Valid : compactGapChunkValid ramseyRepresentatives 48 160 compactRow48Part160 = true := by
  decide +kernel

private def compactRow48Part192 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 2 5 1,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0
]

private theorem compactRow48Part192Valid : compactGapChunkValid ramseyRepresentatives 48 192 compactRow48Part192 = true := by
  decide +kernel

private def compactRow48Part224 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .byReference 51 5 44,
  .byReference 48 5 9,
  .byReference 54 5 121,
  .byReference 72 7 43,
  .rejected 5 7 0,
  .byReference 10 1 22,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0
]

private theorem compactRow48Part224Valid : compactGapChunkValid ramseyRepresentatives 48 224 compactRow48Part224 = true := by
  decide +kernel

def ramseyCompactGapRow48 : List CompactGapCertificate :=
  compactRow48Part0 ++ compactRow48Part32 ++ compactRow48Part64 ++ compactRow48Part96 ++ compactRow48Part128 ++ compactRow48Part160 ++ compactRow48Part192 ++ compactRow48Part224

theorem ramseyCompactGapRow48Valid : compactGapRowValid ramseyRepresentatives 48 ramseyCompactGapRow48 = true := by
  unfold ramseyCompactGapRow48
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow48Part0Valid ?_
  refine compactGapChunk_append compactRow48Part32Valid ?_
  refine compactGapChunk_append compactRow48Part64Valid ?_
  refine compactGapChunk_append compactRow48Part96Valid ?_
  refine compactGapChunk_append compactRow48Part128Valid ?_
  refine compactGapChunk_append compactRow48Part160Valid ?_
  refine compactGapChunk_append compactRow48Part192Valid ?_
  exact compactRow48Part224Valid
