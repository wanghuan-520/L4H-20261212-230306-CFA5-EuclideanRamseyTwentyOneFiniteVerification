import RamseyGapCheck

private def row9Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .accepted 2 1 0 3 1,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 0]

private theorem row9Part0Valid : gapChunkValid 9 0 row9Part0 = true := by
  decide +kernel

private def row9Part32 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .accepted 2 1 0 3 2]

private theorem row9Part32Valid : gapChunkValid 9 32 row9Part32 = true := by
  decide +kernel

def ramseyGapRow9 : List GapCertificate :=
  row9Part0 ++ row9Part32

theorem ramseyGapRow9Valid : gapRowValid 9 ramseyGapRow9 = true := by
  unfold ramseyGapRow9
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row9Part0Valid ?_
  exact row9Part32Valid
