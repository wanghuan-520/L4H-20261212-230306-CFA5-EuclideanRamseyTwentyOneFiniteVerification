import RamseyGapRepresentatives

private def compactRow11Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 3 11 5,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 6 7 0
]

private theorem compactRow11Part0Valid : compactGapChunkValid ramseyRepresentatives 11 0 compactRow11Part0 = true := by
  decide +kernel

private def compactRow11Part32 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 2 1,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 3 11 7
]

private theorem compactRow11Part32Valid : compactGapChunkValid ramseyRepresentatives 11 32 compactRow11Part32 = true := by
  decide +kernel

def ramseyCompactGapRow11 : List CompactGapCertificate :=
  compactRow11Part0 ++ compactRow11Part32

theorem ramseyCompactGapRow11Valid : compactGapRowValid ramseyRepresentatives 11 ramseyCompactGapRow11 = true := by
  unfold ramseyCompactGapRow11
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow11Part0Valid ?_
  exact compactRow11Part32Valid
