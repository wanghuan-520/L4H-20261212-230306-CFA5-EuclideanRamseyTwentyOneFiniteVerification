import RamseyGapCheck

private def row10Part0 : List GapCertificate := [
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
  .rejected 7 8 0]

private theorem row10Part0Valid : gapChunkValid 10 0 row10Part0 = true := by
  decide +kernel

private def row10Part32 : List GapCertificate := [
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
  .rejected 0 2 0]

private theorem row10Part32Valid : gapChunkValid 10 32 row10Part32 = true := by
  decide +kernel

def ramseyGapRow10 : List GapCertificate :=
  row10Part0 ++ row10Part32

theorem ramseyGapRow10Valid : gapRowValid 10 ramseyGapRow10 = true := by
  unfold ramseyGapRow10
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row10Part0Valid ?_
  exact row10Part32Valid
