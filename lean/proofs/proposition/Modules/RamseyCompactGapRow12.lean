import RamseyGapRepresentatives

private def compactRow12Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 2 4 0
]

private theorem compactRow12Part0Valid : compactGapChunkValid ramseyRepresentatives 12 0 compactRow12Part0 = true := by
  decide +kernel

private def compactRow12Part32 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 5 7 0
]

private theorem compactRow12Part32Valid : compactGapChunkValid ramseyRepresentatives 12 32 compactRow12Part32 = true := by
  decide +kernel

def ramseyCompactGapRow12 : List CompactGapCertificate :=
  compactRow12Part0 ++ compactRow12Part32

theorem ramseyCompactGapRow12Valid : compactGapRowValid ramseyRepresentatives 12 ramseyCompactGapRow12 = true := by
  unfold ramseyCompactGapRow12
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow12Part0Valid ?_
  exact compactRow12Part32Valid
