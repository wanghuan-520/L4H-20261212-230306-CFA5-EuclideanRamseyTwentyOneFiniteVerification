import RamseyGapCheck

private def row44Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 60 7 0 14 5,
  .accepted 10 1 0 4 1,
  .accepted 48 5 7 9 1,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 3 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 1 3 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 3 4 0]

private theorem row44Part0Valid : gapChunkValid 44 0 row44Part0 = true := by
  decide +kernel

private def row44Part32 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .accepted 10 1 9 11 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 6 8 0,
  .rejected 0 1 0]

private theorem row44Part32Valid : gapChunkValid 44 32 row44Part32 = true := by
  decide +kernel

private def row44Part64 : List GapCertificate := [
  .rejected 8 9 0,
  .accepted 129 14 1 15 8,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 48 5 0 10 9,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 1 3 1,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 0 2 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 5 6 0]

private theorem row44Part64Valid : gapChunkValid 44 64 row44Part64 = true := by
  decide +kernel

private def row44Part96 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 2 9 2,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 2 9 5,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 5 6 0]

private theorem row44Part96Valid : gapChunkValid 44 96 row44Part96 = true := by
  decide +kernel

private def row44Part128 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 1 3 0,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 48 5 0 10 6,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 129 14 1 15 13,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 4 6 0]

private theorem row44Part128Valid : gapChunkValid 44 128 row44Part128 = true := by
  decide +kernel

private def row44Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .accepted 10 1 9 11 1,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 2 3 0]

private theorem row44Part160Valid : gapChunkValid 44 160 row44Part160 = true := by
  decide +kernel

private def row44Part192 : List GapCertificate := [
  .rejected 1 3 1,
  .rejected 4 6 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 5 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 48 5 7 9 0,
  .accepted 10 1 0 4 1,
  .accepted 60 7 0 14 2,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 2 3 0]

private theorem row44Part192Valid : gapChunkValid 44 192 row44Part192 = true := by
  decide +kernel

def ramseyGapRow44 : List GapCertificate :=
  row44Part0 ++ row44Part32 ++ row44Part64 ++ row44Part96 ++ row44Part128 ++ row44Part160 ++ row44Part192

theorem ramseyGapRow44Valid : gapRowValid 44 ramseyGapRow44 = true := by
  unfold ramseyGapRow44
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row44Part0Valid ?_
  refine gapChunk_append row44Part32Valid ?_
  refine gapChunk_append row44Part64Valid ?_
  refine gapChunk_append row44Part96Valid ?_
  refine gapChunk_append row44Part128Valid ?_
  refine gapChunk_append row44Part160Valid ?_
  exact row44Part192Valid
