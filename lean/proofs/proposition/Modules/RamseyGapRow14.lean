import RamseyGapCheck

private def row14Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 9 11 0,
  .accepted 3 1 9 11 0,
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
  .rejected 3 4 0]

private theorem row14Part0Valid : gapChunkValid 14 0 row14Part0 = true := by
  decide +kernel

private def row14Part32 : List GapCertificate := [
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
  .rejected 0 2 0]

private theorem row14Part32Valid : gapChunkValid 14 32 row14Part32 = true := by
  decide +kernel

private def row14Part64 : List GapCertificate := [
  .rejected 2 4 1,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 3 1 9 11 1,
  .rejected 9 11 1]

private theorem row14Part64Valid : gapChunkValid 14 64 row14Part64 = true := by
  decide +kernel

def ramseyGapRow14 : List GapCertificate :=
  row14Part0 ++ row14Part32 ++ row14Part64

theorem ramseyGapRow14Valid : gapRowValid 14 ramseyGapRow14 = true := by
  unfold ramseyGapRow14
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row14Part0Valid ?_
  refine gapChunk_append row14Part32Valid ?_
  exact row14Part64Valid
