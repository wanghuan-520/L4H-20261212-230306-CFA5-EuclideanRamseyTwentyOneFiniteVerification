import RamseyGapRepresentatives

private def compactRow15Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 0 2 1,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 3 1
]

private theorem compactRow15Part0Valid : compactGapChunkValid ramseyRepresentatives 15 0 compactRow15Part0 = true := by
  decide +kernel

private def compactRow15Part32 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 6 8 0
]

private theorem compactRow15Part32Valid : compactGapChunkValid ramseyRepresentatives 15 32 compactRow15Part32 = true := by
  decide +kernel

private def compactRow15Part64 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 9 10 0
]

private theorem compactRow15Part64Valid : compactGapChunkValid ramseyRepresentatives 15 64 compactRow15Part64 = true := by
  decide +kernel

def ramseyCompactGapRow15 : List CompactGapCertificate :=
  compactRow15Part0 ++ compactRow15Part32 ++ compactRow15Part64

theorem ramseyCompactGapRow15Valid : compactGapRowValid ramseyRepresentatives 15 ramseyCompactGapRow15 = true := by
  unfold ramseyCompactGapRow15
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow15Part0Valid ?_
  refine compactGapChunk_append compactRow15Part32Valid ?_
  exact compactRow15Part64Valid
