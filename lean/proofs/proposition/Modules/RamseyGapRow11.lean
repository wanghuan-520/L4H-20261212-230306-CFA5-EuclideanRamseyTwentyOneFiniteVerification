import RamseyGapCheck

private def row11Part0 : List GapCertificate := [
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
  .rejected 6 7 0]

private theorem row11Part0Valid : gapChunkValid 11 0 row11Part0 = true := by
  decide +kernel

private def row11Part32 : List GapCertificate := [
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
  .rejected 3 11 7]

private theorem row11Part32Valid : gapChunkValid 11 32 row11Part32 = true := by
  decide +kernel

def ramseyGapRow11 : List GapCertificate :=
  row11Part0 ++ row11Part32

theorem ramseyGapRow11Valid : gapRowValid 11 ramseyGapRow11 = true := by
  unfold ramseyGapRow11
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row11Part0Valid ?_
  exact row11Part32Valid
