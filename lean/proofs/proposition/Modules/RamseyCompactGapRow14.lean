import RamseyGapRepresentatives

private def compactRow14Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 9 11 0,
  .byReference 3 1 4,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 3 4 0
]

private theorem compactRow14Part0Valid : compactGapChunkValid ramseyRepresentatives 14 0 compactRow14Part0 = true := by
  decide +kernel

private def compactRow14Part32 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 5 7 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 8 9 0,
  .rejected 0 2 0
]

private theorem compactRow14Part32Valid : compactGapChunkValid ramseyRepresentatives 14 32 compactRow14Part32 = true := by
  decide +kernel

private def compactRow14Part64 : List CompactGapCertificate := [
  .rejected 2 4 1,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .byReference 3 1 4,
  .rejected 9 11 1
]

private theorem compactRow14Part64Valid : compactGapChunkValid ramseyRepresentatives 14 64 compactRow14Part64 = true := by
  decide +kernel

def ramseyCompactGapRow14 : List CompactGapCertificate :=
  compactRow14Part0 ++ compactRow14Part32 ++ compactRow14Part64

theorem ramseyCompactGapRow14Valid : compactGapRowValid ramseyRepresentatives 14 ramseyCompactGapRow14 = true := by
  unfold ramseyCompactGapRow14
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow14Part0Valid ?_
  refine compactGapChunk_append compactRow14Part32Valid ?_
  exact compactRow14Part64Valid
