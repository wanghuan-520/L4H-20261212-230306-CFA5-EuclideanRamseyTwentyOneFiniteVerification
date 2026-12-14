import RamseyGapRepresentatives

private def compactRow10Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 1 2 0,
  .rejected 6 8 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 5 6 0,
  .rejected 6 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0
]

private theorem compactRow10Part0Valid : compactGapChunkValid ramseyRepresentatives 10 0 compactRow10Part0 = true := by
  decide +kernel

private def compactRow10Part32 : List CompactGapCertificate := [
  .rejected 6 8 1,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 6 8 0,
  .rejected 1 2 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 0 2 0
]

private theorem compactRow10Part32Valid : compactGapChunkValid ramseyRepresentatives 10 32 compactRow10Part32 = true := by
  decide +kernel

def ramseyCompactGapRow10 : List CompactGapCertificate :=
  compactRow10Part0 ++ compactRow10Part32

theorem ramseyCompactGapRow10Valid : compactGapRowValid ramseyRepresentatives 10 ramseyCompactGapRow10 = true := by
  unfold ramseyCompactGapRow10
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow10Part0Valid ?_
  exact compactRow10Part32Valid
