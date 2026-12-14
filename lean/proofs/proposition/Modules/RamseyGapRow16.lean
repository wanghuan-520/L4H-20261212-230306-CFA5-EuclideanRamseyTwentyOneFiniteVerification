import RamseyGapCheck

private def row16Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 7 0]

private theorem row16Part0Valid : gapChunkValid 16 0 row16Part0 = true := by
  decide +kernel

private def row16Part32 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0]

private theorem row16Part32Valid : gapChunkValid 16 32 row16Part32 = true := by
  decide +kernel

private def row16Part64 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0]

private theorem row16Part64Valid : gapChunkValid 16 64 row16Part64 = true := by
  decide +kernel

def ramseyGapRow16 : List GapCertificate :=
  row16Part0 ++ row16Part32 ++ row16Part64

theorem ramseyGapRow16Valid : gapRowValid 16 ramseyGapRow16 = true := by
  unfold ramseyGapRow16
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row16Part0Valid ?_
  refine gapChunk_append row16Part32Valid ?_
  exact row16Part64Valid
