import RamseyGapCheck

private def row27Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .accepted 6 1 0 3 1,
  .rejected 9 11 1,
  .accepted 6 1 0 3 2,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row27Part0Valid : gapChunkValid 27 0 row27Part0 = true := by
  decide +kernel

private def row27Part32 : List GapCertificate := [
  .rejected 6 7 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .accepted 6 1 0 3 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row27Part32Valid : gapChunkValid 27 32 row27Part32 = true := by
  decide +kernel

private def row27Part64 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 3 10 6,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 3 10 1,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .accepted 6 1 0 3 2]

private theorem row27Part64Valid : gapChunkValid 27 64 row27Part64 = true := by
  decide +kernel

private def row27Part96 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 2 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0]

private theorem row27Part96Valid : gapChunkValid 27 96 row27Part96 = true := by
  decide +kernel

private def row27Part128 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 3 4 0,
  .accepted 6 1 0 3 1,
  .rejected 9 11 0,
  .accepted 6 1 0 3 2,
  .rejected 9 11 1,
  .rejected 6 7 0]

private theorem row27Part128Valid : gapChunkValid 27 128 row27Part128 = true := by
  decide +kernel

def ramseyGapRow27 : List GapCertificate :=
  row27Part0 ++ row27Part32 ++ row27Part64 ++ row27Part96 ++ row27Part128

theorem ramseyGapRow27Valid : gapRowValid 27 ramseyGapRow27 = true := by
  unfold ramseyGapRow27
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row27Part0Valid ?_
  refine gapChunk_append row27Part32Valid ?_
  refine gapChunk_append row27Part64Valid ?_
  refine gapChunk_append row27Part96Valid ?_
  exact row27Part128Valid
