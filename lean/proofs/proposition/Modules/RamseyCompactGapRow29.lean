import RamseyGapRepresentatives

private def compactRow29Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 11 0,
  .byReference 7 1 31,
  .byReference 32 5 32,
  .byReference 17 3 33,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 9 11 1,
  .byReference 7 1 34,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 1 8 5,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 2 4 1,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 8 10 1
]

private theorem compactRow29Part0Valid : compactGapChunkValid ramseyRepresentatives 29 0 compactRow29Part0 = true := by
  decide +kernel

private def compactRow29Part32 : List CompactGapCertificate := [
  .rejected 3 4 0,
  .rejected 9 11 0,
  .rejected 5 7 0,
  .byReference 7 1 35,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .byReference 33 5 36,
  .rejected 4 5 0,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 2 4 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 11 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0
]

private theorem compactRow29Part32Valid : compactGapChunkValid ramseyRepresentatives 29 32 compactRow29Part32 = true := by
  decide +kernel

private def compactRow29Part64 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .byReference 67 10 37,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .byReference 67 10 37,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 11 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 2 4 1,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 6 8 0,
  .rejected 9 10 0
]

private theorem compactRow29Part64Valid : compactGapChunkValid ramseyRepresentatives 29 64 compactRow29Part64 = true := by
  decide +kernel

private def compactRow29Part96 : List CompactGapCertificate := [
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 4 5 0,
  .byReference 33 5 36,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 8 10 0,
  .rejected 0 2 1,
  .byReference 7 1 35,
  .rejected 5 7 1,
  .rejected 9 11 1,
  .rejected 3 4 0,
  .rejected 8 10 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 2 4 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 2 3 0,
  .rejected 0 2 0
]

private theorem compactRow29Part96Valid : compactGapChunkValid ramseyRepresentatives 29 96 compactRow29Part96 = true := by
  decide +kernel

private def compactRow29Part128 : List CompactGapCertificate := [
  .rejected 1 8 2,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 2 1,
  .byReference 7 1 34,
  .rejected 9 11 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .byReference 17 3 33,
  .byReference 32 5 32,
  .byReference 7 1 31,
  .rejected 9 11 1,
  .rejected 5 6 0
]

private theorem compactRow29Part128Valid : compactGapChunkValid ramseyRepresentatives 29 128 compactRow29Part128 = true := by
  decide +kernel

def ramseyCompactGapRow29 : List CompactGapCertificate :=
  compactRow29Part0 ++ compactRow29Part32 ++ compactRow29Part64 ++ compactRow29Part96 ++ compactRow29Part128

theorem ramseyCompactGapRow29Valid : compactGapRowValid ramseyRepresentatives 29 ramseyCompactGapRow29 = true := by
  unfold ramseyCompactGapRow29
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow29Part0Valid ?_
  refine compactGapChunk_append compactRow29Part32Valid ?_
  refine compactGapChunk_append compactRow29Part64Valid ?_
  refine compactGapChunk_append compactRow29Part96Valid ?_
  exact compactRow29Part128Valid
