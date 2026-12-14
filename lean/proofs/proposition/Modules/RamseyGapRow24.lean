import RamseyGapCheck

private def row24Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .accepted 5 1 0 6 2,
  .rejected 0 7 5,
  .accepted 24 5 0 3 2,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 7 9 0]

private theorem row24Part0Valid : gapChunkValid 24 0 row24Part0 = true := by
  decide +kernel

private def row24Part32 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 8 1,
  .rejected 0 2 1,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 6 8 1,
  .rejected 4 5 0]

private theorem row24Part32Valid : gapChunkValid 24 32 row24Part32 = true := by
  decide +kernel

private def row24Part64 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 5 8 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 2 0]

private theorem row24Part64Valid : gapChunkValid 24 64 row24Part64 = true := by
  decide +kernel

private def row24Part96 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 24 5 0 3 1,
  .rejected 0 7 2,
  .accepted 5 1 0 6 1,
  .rejected 6 7 0]

private theorem row24Part96Valid : gapChunkValid 24 96 row24Part96 = true := by
  decide +kernel

def ramseyGapRow24 : List GapCertificate :=
  row24Part0 ++ row24Part32 ++ row24Part64 ++ row24Part96

theorem ramseyGapRow24Valid : gapRowValid 24 ramseyGapRow24 = true := by
  unfold ramseyGapRow24
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row24Part0Valid ?_
  refine gapChunk_append row24Part32Valid ?_
  refine gapChunk_append row24Part64Valid ?_
  exact row24Part96Valid
