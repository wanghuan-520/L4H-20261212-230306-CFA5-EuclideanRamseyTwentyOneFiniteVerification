import RamseyGapRepresentatives

private def compactRow20Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 2 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1
]

private theorem compactRow20Part0Valid : compactGapChunkValid ramseyRepresentatives 20 0 compactRow20Part0 = true := by
  decide +kernel

private def compactRow20Part32 : List CompactGapCertificate := [
  .rejected 8 10 1,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 5 8 1,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0
]

private theorem compactRow20Part32Valid : compactGapChunkValid ramseyRepresentatives 20 32 compactRow20Part32 = true := by
  decide +kernel

private def compactRow20Part64 : List CompactGapCertificate := [
  .rejected 6 8 1,
  .rejected 5 8 2,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 7 8 0
]

private theorem compactRow20Part64Valid : compactGapChunkValid ramseyRepresentatives 20 64 compactRow20Part64 = true := by
  decide +kernel

private def compactRow20Part96 : List CompactGapCertificate := [
  .rejected 8 10 1,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 7 8 0
]

private theorem compactRow20Part96Valid : compactGapChunkValid ramseyRepresentatives 20 96 compactRow20Part96 = true := by
  decide +kernel

def ramseyCompactGapRow20 : List CompactGapCertificate :=
  compactRow20Part0 ++ compactRow20Part32 ++ compactRow20Part64 ++ compactRow20Part96

theorem ramseyCompactGapRow20Valid : compactGapRowValid ramseyRepresentatives 20 ramseyCompactGapRow20 = true := by
  unfold ramseyCompactGapRow20
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow20Part0Valid ?_
  refine compactGapChunk_append compactRow20Part32Valid ?_
  refine compactGapChunk_append compactRow20Part64Valid ?_
  exact compactRow20Part96Valid
