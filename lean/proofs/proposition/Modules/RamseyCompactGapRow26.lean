import RamseyGapRepresentatives

private def compactRow26Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .byReference 6 1 1,
  .byReference 6 1 28,
  .rejected 9 11 1,
  .rejected 1 18 16,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 9 11 1,
  .byReference 6 1 2,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 4 6 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 3 10 2,
  .rejected 2 3 0
]

private theorem compactRow26Part0Valid : compactGapChunkValid ramseyRepresentatives 26 0 compactRow26Part0 = true := by
  decide +kernel

private def compactRow26Part32 : List CompactGapCertificate := [
  .rejected 6 8 1,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 3 6 2,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .byReference 28 5 3,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 9 11 0
]

private theorem compactRow26Part32Valid : compactGapChunkValid ramseyRepresentatives 26 32 compactRow26Part32 = true := by
  decide +kernel

private def compactRow26Part64 : List CompactGapCertificate := [
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 1,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .byReference 28 5 3,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 3 6 1,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 7 8 0
]

private theorem compactRow26Part64Valid : compactGapChunkValid ramseyRepresentatives 26 64 compactRow26Part64 = true := by
  decide +kernel

private def compactRow26Part96 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 6 8 0,
  .rejected 2 3 0,
  .rejected 3 10 5,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 4 6 1,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .byReference 6 1 2,
  .rejected 9 11 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 1 18 1,
  .rejected 9 11 0,
  .byReference 6 1 28
]

private theorem compactRow26Part96Valid : compactGapChunkValid ramseyRepresentatives 26 96 compactRow26Part96 = true := by
  decide +kernel

private def compactRow26Part128 : List CompactGapCertificate := [
  .byReference 6 1 1,
  .rejected 6 7 0
]

private theorem compactRow26Part128Valid : compactGapChunkValid ramseyRepresentatives 26 128 compactRow26Part128 = true := by
  decide +kernel

def ramseyCompactGapRow26 : List CompactGapCertificate :=
  compactRow26Part0 ++ compactRow26Part32 ++ compactRow26Part64 ++ compactRow26Part96 ++ compactRow26Part128

theorem ramseyCompactGapRow26Valid : compactGapRowValid ramseyRepresentatives 26 ramseyCompactGapRow26 = true := by
  unfold ramseyCompactGapRow26
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow26Part0Valid ?_
  refine compactGapChunk_append compactRow26Part32Valid ?_
  refine compactGapChunk_append compactRow26Part64Valid ?_
  refine compactGapChunk_append compactRow26Part96Valid ?_
  exact compactRow26Part128Valid
