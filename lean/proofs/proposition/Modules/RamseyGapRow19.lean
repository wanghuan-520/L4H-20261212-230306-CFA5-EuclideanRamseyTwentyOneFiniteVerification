import RamseyGapCheck

private def row19Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 2 1,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 3 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row19Part0Valid : gapChunkValid 19 0 row19Part0 = true := by
  decide +kernel

private def row19Part32 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 4 5 0]

private theorem row19Part32Valid : gapChunkValid 19 32 row19Part32 = true := by
  decide +kernel

private def row19Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 3 2,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 5 7 0,
  .rejected 8 9 0]

private theorem row19Part64Valid : gapChunkValid 19 64 row19Part64 = true := by
  decide +kernel

def ramseyGapRow19 : List GapCertificate :=
  row19Part0 ++ row19Part32 ++ row19Part64

theorem ramseyGapRow19Valid : gapRowValid 19 ramseyGapRow19 = true := by
  unfold ramseyGapRow19
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row19Part0Valid ?_
  refine gapChunk_append row19Part32Valid ?_
  exact row19Part64Valid
