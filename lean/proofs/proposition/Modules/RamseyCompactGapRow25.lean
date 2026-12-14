import RamseyGapRepresentatives

private def compactRow25Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .byReference 11 2 23,
  .byReference 41 7 24,
  .byReference 29 5 25,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 4 5 0,
  .rejected 4 7 2,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 4 13 5,
  .rejected 0 14 1,
  .rejected 0 2 0
]

private theorem compactRow25Part0Valid : compactGapChunkValid ramseyRepresentatives 25 0 compactRow25Part0 = true := by
  decide +kernel

private def compactRow25Part32 : List CompactGapCertificate := [
  .rejected 8 10 1,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .byReference 27 5 26,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .byReference 6 1 27,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 4 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 8 0
]

private theorem compactRow25Part32Valid : compactGapChunkValid ramseyRepresentatives 25 32 compactRow25Part32 = true := by
  decide +kernel

private def compactRow25Part64 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 6 1,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .byReference 6 1 27,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .byReference 27 5 26,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 8 10 0,
  .rejected 0 2 1,
  .rejected 0 14 6
]

private theorem compactRow25Part64Valid : compactGapChunkValid ramseyRepresentatives 25 64 compactRow25Part64 = true := by
  decide +kernel

private def compactRow25Part96 : List CompactGapCertificate := [
  .rejected 4 13 4,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 4 7 1,
  .rejected 4 5 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 8 10 1,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 8 10 1,
  .byReference 29 5 25,
  .byReference 41 7 24,
  .byReference 11 2 23,
  .rejected 6 7 0
]

private theorem compactRow25Part96Valid : compactGapChunkValid ramseyRepresentatives 25 96 compactRow25Part96 = true := by
  decide +kernel

def ramseyCompactGapRow25 : List CompactGapCertificate :=
  compactRow25Part0 ++ compactRow25Part32 ++ compactRow25Part64 ++ compactRow25Part96

theorem ramseyCompactGapRow25Valid : compactGapRowValid ramseyRepresentatives 25 ramseyCompactGapRow25 = true := by
  unfold ramseyCompactGapRow25
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow25Part0Valid ?_
  refine compactGapChunk_append compactRow25Part32Valid ?_
  refine compactGapChunk_append compactRow25Part64Valid ?_
  exact compactRow25Part96Valid
