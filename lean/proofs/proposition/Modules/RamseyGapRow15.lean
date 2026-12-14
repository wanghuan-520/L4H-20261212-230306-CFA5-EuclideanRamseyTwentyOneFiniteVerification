import RamseyGapCheck

private def row15Part0 : List GapCertificate := [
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
  .rejected 1 3 1]

private theorem row15Part0Valid : gapChunkValid 15 0 row15Part0 = true := by
  decide +kernel

private def row15Part32 : List GapCertificate := [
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
  .rejected 6 8 0]

private theorem row15Part32Valid : gapChunkValid 15 32 row15Part32 = true := by
  decide +kernel

private def row15Part64 : List GapCertificate := [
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
  .rejected 9 10 0]

private theorem row15Part64Valid : gapChunkValid 15 64 row15Part64 = true := by
  decide +kernel

def ramseyGapRow15 : List GapCertificate :=
  row15Part0 ++ row15Part32 ++ row15Part64

theorem ramseyGapRow15Valid : gapRowValid 15 ramseyGapRow15 = true := by
  unfold ramseyGapRow15
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row15Part0Valid ?_
  refine gapChunk_append row15Part32Valid ?_
  exact row15Part64Valid
