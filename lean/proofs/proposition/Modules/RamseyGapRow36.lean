import RamseyGapCheck

private def row36Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .accepted 15 2 0 6 2,
  .accepted 8 1 0 3 1,
  .accepted 8 1 0 4 1,
  .accepted 36 5 0 3 2,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row36Part0Valid : gapChunkValid 36 0 row36Part0 = true := by
  decide +kernel

private def row36Part32 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 7 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .accepted 8 1 0 10 2,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 8 1]

private theorem row36Part32Valid : gapChunkValid 36 32 row36Part32 = true := by
  decide +kernel

private def row36Part64 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 2 4 0,
  .rejected 0 2 1,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 9 2,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 6 8 1,
  .rejected 2 3 0,
  .rejected 6 7 0]

private theorem row36Part64Valid : gapChunkValid 36 64 row36Part64 = true := by
  decide +kernel

private def row36Part96 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 3 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .accepted 8 1 0 10 3,
  .rejected 3 4 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 7 1]

private theorem row36Part96Valid : gapChunkValid 36 96 row36Part96 = true := by
  decide +kernel

private def row36Part128 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 0 2 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 4 5 0]

private theorem row36Part128Valid : gapChunkValid 36 128 row36Part128 = true := by
  decide +kernel

private def row36Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .accepted 36 5 0 3 1,
  .accepted 8 1 0 4 1,
  .accepted 8 1 0 3 2,
  .accepted 15 2 0 6 1,
  .rejected 8 9 0,
  .rejected 3 4 0]

private theorem row36Part160Valid : gapChunkValid 36 160 row36Part160 = true := by
  decide +kernel

def ramseyGapRow36 : List GapCertificate :=
  row36Part0 ++ row36Part32 ++ row36Part64 ++ row36Part96 ++ row36Part128 ++ row36Part160

theorem ramseyGapRow36Valid : gapRowValid 36 ramseyGapRow36 = true := by
  unfold ramseyGapRow36
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row36Part0Valid ?_
  refine gapChunk_append row36Part32Valid ?_
  refine gapChunk_append row36Part64Valid ?_
  refine gapChunk_append row36Part96Valid ?_
  refine gapChunk_append row36Part128Valid ?_
  exact row36Part160Valid
