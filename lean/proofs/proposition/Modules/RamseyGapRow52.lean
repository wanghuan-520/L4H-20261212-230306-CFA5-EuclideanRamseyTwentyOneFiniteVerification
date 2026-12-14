import RamseyGapCheck

private def row52Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .accepted 12 1 9 11 0,
  .accepted 198 17 0 17 9,
  .accepted 12 1 6 8 1,
  .accepted 56 5 7 9 1,
  .rejected 9 11 1,
  .accepted 152 15 1 7 4,
  .rejected 1 18 16,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .accepted 12 1 0 1 0,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 5 7 0]

private theorem row52Part0Valid : gapChunkValid 52 0 row52Part0 = true := by
  decide +kernel

private def row52Part32 : List GapCertificate := [
  .rejected 4 6 0,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 10 2,
  .rejected 5 6 0,
  .rejected 2 3 0,
  .rejected 5 7 0]

private theorem row52Part32Valid : gapChunkValid 52 32 row52Part32 = true := by
  decide +kernel

private def row52Part64 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 6 2,
  .accepted 57 5 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .accepted 176 15 1 13 7,
  .accepted 56 5 7 8 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 0 2 1,
  .rejected 2 3 0,
  .rejected 5 6 0]

private theorem row52Part64Valid : gapChunkValid 52 64 row52Part64 = true := by
  decide +kernel

private def row52Part96 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 1 3 0,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 8 2,
  .rejected 5 7 1,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 8 9 0]

private theorem row52Part96Valid : gapChunkValid 52 96 row52Part96 = true := by
  decide +kernel

private def row52Part128 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 5 7 0,
  .rejected 3 8 3,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0]

private theorem row52Part128Valid : gapChunkValid 52 128 row52Part128 = true := by
  decide +kernel

private def row52Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 1 3 1,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .accepted 56 5 7 8 0,
  .accepted 176 15 1 13 11,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .accepted 57 5 8 9 0,
  .rejected 3 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0]

private theorem row52Part160Valid : gapChunkValid 52 160 row52Part160 = true := by
  decide +kernel

private def row52Part192 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 5 7 1,
  .rejected 2 3 0,
  .rejected 5 6 0,
  .rejected 3 10 5,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0]

private theorem row52Part192Valid : gapChunkValid 52 192 row52Part192 = true := by
  decide +kernel

private def row52Part224 : List GapCertificate := [
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 1 3 1,
  .rejected 4 6 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 8 10 1,
  .accepted 12 1 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 1 18 1,
  .accepted 152 15 1 7 5,
  .rejected 9 11 0,
  .accepted 56 5 7 9 0,
  .accepted 12 1 6 8 0,
  .accepted 198 17 0 17 8]

private theorem row52Part224Valid : gapChunkValid 52 224 row52Part224 = true := by
  decide +kernel

private def row52Part256 : List GapCertificate := [
  .accepted 12 1 9 11 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row52Part256Valid : gapChunkValid 52 256 row52Part256 = true := by
  decide +kernel

def ramseyGapRow52 : List GapCertificate :=
  row52Part0 ++ row52Part32 ++ row52Part64 ++ row52Part96 ++ row52Part128 ++ row52Part160 ++ row52Part192 ++ row52Part224 ++ row52Part256

theorem ramseyGapRow52Valid : gapRowValid 52 ramseyGapRow52 = true := by
  unfold ramseyGapRow52
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row52Part0Valid ?_
  refine gapChunk_append row52Part32Valid ?_
  refine gapChunk_append row52Part64Valid ?_
  refine gapChunk_append row52Part96Valid ?_
  refine gapChunk_append row52Part128Valid ?_
  refine gapChunk_append row52Part160Valid ?_
  refine gapChunk_append row52Part192Valid ?_
  refine gapChunk_append row52Part224Valid ?_
  exact row52Part256Valid
