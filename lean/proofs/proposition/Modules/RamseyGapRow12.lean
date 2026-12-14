import RamseyGapCheck

private def row12Part0 : List GapCertificate := [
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
  .rejected 2 4 0]

private theorem row12Part0Valid : gapChunkValid 12 0 row12Part0 = true := by
  decide +kernel

private def row12Part32 : List GapCertificate := [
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
  .rejected 5 7 0]

private theorem row12Part32Valid : gapChunkValid 12 32 row12Part32 = true := by
  decide +kernel

def ramseyGapRow12 : List GapCertificate :=
  row12Part0 ++ row12Part32

theorem ramseyGapRow12Valid : gapRowValid 12 ramseyGapRow12 = true := by
  unfold ramseyGapRow12
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row12Part0Valid ?_
  exact row12Part32Valid
