import IGBlueprint.Lib.N28_2CommonPrefix

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A common directed outgoing piece has common subpieces in any
prescribed neighborhoods of two locally simple starting visits.
This does not assume the entire shared piece is simple. -/
theorem sameOut_short {a b : Passage} {s t δ ε : ℝ}
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hIa : OrdConnected a.I) (hIb : OrdConnected b.I)
    (hsa : a.localArc s) (htb : b.localArc t) (hδ : 0 < δ) (hε : 0 < ε)
    (he : a.sameOut b s t) :
    ∃ u ∈ Ioo s (s+δ), ∃ v ∈ Ioo t (t+ε),
      u ∈ a.I ∧ v ∈ b.I ∧ a.piece s u = b.piece t v := by
  obtain ⟨U,hU,V,hV,hsU,htV,heq⟩ := he
  obtain ⟨d,hd,hda,_,hia,_⟩ := hsa
  obtain ⟨e,he,hdb,_,hib,_⟩ := htb
  have hsI : s ∈ a.I := hda ⟨by linarith,by linarith⟩
  have htI : t ∈ b.I := hdb ⟨by linarith,by linarith⟩
  let p := intervalRaw a hsU.le (ha.mono (hIa.out hsI hU))
  let q := intervalRaw b htV.le (hb.mono (hIb.out htI hV))
  have hpeq : Curve.ofRaw p = Curve.ofRaw q := by
    rw [← intervalRaw_piece,← intervalRaw_piece]
    exact heq
  let x : unitInterval := ⟨min (min δ d) (U-s)/(2*(U-s)),
    ⟨div_nonneg (le_of_lt (lt_min (lt_min hδ hd) (sub_pos.2 hsU))) (by positivity),
      (div_le_one (by positivity)).2 (by have h := min_le_right (min δ d) (U-s); linarith)⟩⟩
  let y : unitInterval := ⟨min (min ε e) (V-t)/(2*(V-t)),
    ⟨div_nonneg (le_of_lt (lt_min (lt_min hε he) (sub_pos.2 htV))) (by positivity),
      (div_le_one (by positivity)).2 (by have h := min_le_right (min ε e) (V-t); linarith)⟩⟩
  have hx0 : 0 < (x : ℝ) := div_pos (lt_min (lt_min hδ hd) (sub_pos.2 hsU)) (by positivity)
  have hy0 : 0 < (y : ℝ) := div_pos (lt_min (lt_min hε he) (sub_pos.2 htV)) (by positivity)
  have hx : intervalTime s U x = s+min (min δ d) (U-s)/2 := by
    dsimp [intervalTime,x]
    field_simp [sub_ne_zero.2 hsU.ne']
    ring
  have hy : intervalTime t V y = t+min (min ε e) (V-t)/2 := by
    dsimp [intervalTime,y]
    field_simp [sub_ne_zero.2 htV.ne']
    ring
  have hxs : intervalTime s U x ∈ Ioo s (s+δ) ∩ Icc (s-d) (s+d) := by
    rw [hx]
    have hmin := lt_min (lt_min hδ hd) (sub_pos.2 hsU)
    have hδ' := (min_le_left (min δ d) (U-s)).trans (min_le_left δ d)
    have hd' := (min_le_left (min δ d) (U-s)).trans (min_le_right δ d)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hyt : intervalTime t V y ∈ Ioo t (t+ε) ∩ Icc (t-e) (t+e) := by
    rw [hy]
    have hmin := lt_min (lt_min hε he) (sub_pos.2 htV)
    have hε' := (min_le_left (min ε e) (V-t)).trans (min_le_left ε e)
    have he' := (min_le_left (min ε e) (V-t)).trans (min_le_right ε e)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hpx : p x ≠ p 0 := by
    intro h
    have hh : a.pos (intervalTime s U x) = a.pos s := by
      simpa [p,intervalRaw,intervalTime] using OnePoint.coe_injective h
    exact hxs.1.1.ne' (hia hxs.2 ⟨by linarith,by linarith⟩ hh)
  have hqy : q y ≠ q 0 := by
    intro h
    have hh : b.pos (intervalTime t V y) = b.pos t := by
      simpa [q,intervalRaw,intervalTime] using OnePoint.coe_injective h
    exact hyt.1.1.ne' (hib hyt.2 ⟨by linarith,by linarith⟩ hh)
  obtain ⟨u,v,hu0,hux,hv0,hvy,hcut⟩ := common_short_raw_prefix hpx hqy hpeq
  have hu : intervalTime s U u ∈ Ioo s (s+δ) := by
    have hmon := intervalTime_strictMono hsU
    exact ⟨by simpa [intervalTime] using hmon hu0,(hmon hux).trans hxs.1.2⟩
  have hv : intervalTime t V v ∈ Ioo t (t+ε) := by
    have hmon := intervalTime_strictMono htV
    exact ⟨by simpa [intervalTime] using hmon hv0,(hmon hvy).trans hyt.1.2⟩
  have hpCut : a.piece s (intervalTime s U u) = Curve.ofRaw (N6_1C.cut.curry (p,u)) := by
    apply N17_2Chart.ofFun_eq
    intro w
    change pt (a.pos (s+(U-s)*((u : ℝ)*(w : ℝ)))) =
      pt (a.pos (s+(intervalTime s U u-s)*(w : ℝ)))
    congr 2
    unfold intervalTime
    ring
  have hqCut : b.piece t (intervalTime t V v) = Curve.ofRaw (N6_1C.cut.curry (q,v)) := by
    apply N17_2Chart.ofFun_eq
    intro w
    change pt (b.pos (t+(V-t)*((v : ℝ)*(w : ℝ)))) =
      pt (b.pos (t+(intervalTime t V v-t)*(w : ℝ)))
    congr 2
    unfold intervalTime
    ring
  exact ⟨_,hu,_,hv,hIa.out hsI hU (intervalTime_mem hsU.le u),
    hIb.out htI hV (intervalTime_mem htV.le v),hpCut.trans (hcut.trans hqCut.symm)⟩

end IGBlueprint.Lib.N28_2
