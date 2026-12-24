import IGBlueprint.Lib.N78_MyuPth
import IGBlueprint.Lib.N78_MyuCrv
import IGBlueprint.Lib.N78_MywLns
import IGBlueprint.Lib.N78_MwdTal
import IGBlueprint.Lib.N38_1FinDn
import IGBlueprint.Lib.N78_MzeWal
import IGBlueprint.Lib.N43_4FinTim

/-!
# Node 78.1, `TrialBackStep`: the moving path up to its arrival

`path_frame`: `path_out` with the past before the lens. `cut_map`: a time of a chord is a time of the path. `arrive_at`: a path which is off the set `W` before the lens and whose chord is
off `W` before the time `t` has its first point of `W` at the time of the chord point `X t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N77_5Second (Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk exists_clk)
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N78_Mxt (Full Lf)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- **The past, the chord and the tail.** -/
theorem path_frame {A B : Curve} (hW : Whole A) (hB : Moves A B) {l : Lens} (hl : l.incident (heldLift A) ((heldLift A).translate 1)) (hs : l.scaled) :
    ∃ (T : Curve) (K : Set Sph), ∀ B' : Curve, Moves A B' →
      (∀ k : Lens, k.incident (heldLift A) ((heldLift A).translate 1) → k.scaled → k.dom ≠ l.dom →
        k.traversal (relativeLift (heldLift A) B').packedLine = k.traversal (relativeLift (heldLift A) B).packedLine) →
      ∃ r s : ℝ, 0 ≤ r ∧ r < s ∧ s ≤ 1 ∧ (l.traversal (relativeLift (heldLift A) B').packedLine).map (look l) = B'.part r s ∧ B'.part s 1 = T ∧
        B'.run '' Icc 0 r = K ∧ ∀ v ∈ Icc s 1, B'.run v ∉ N78_SlnFin.phys l := by
  obtain ⟨y, hy, ey⟩ := hl.2.1
  obtain ⟨m, hm, em⟩ := exists_idx hW hB (y := y) hy
  have hk := lensAt_spec hm
  have hd : points (lensAt A m).dom = points l.dom := em.trans ey.symm
  have hd' : (lensAt A m).dom = l.dom := Opens.ext hd
  obtain ⟨σ, τ, S⟩ := hB.span hm
  obtain ⟨φ, ψ, hc⟩ := exists_clk hB.lifts.2.1
  refine ⟨B.part (φ τ) 1, ex (relativeLift (heldLift A) B) '' Icc 0 σ, fun B' hB' hsame => ?_⟩
  obtain ⟨p, q, U⟩ := N77_5Second.exists_span hl.1 (N77_5Second.triple_of hB'.lifts).1.hb (hB'.cross l ⟨hl, hs⟩).1
  obtain ⟨φ', ψ', hc'⟩ := exists_clk hB'.lifts.2.1
  have hcore := SeedM.core_of_ordered hB'.lifts
  obtain ⟨n0, n1⟩ := N78_Mlp.ends_same (c := (heldLift A).translate 1) hcore.lf (SeedM.proper_deck hcore.lf 1) (hcore.lo.trans hcore.hi) hk.1.1 hl hd
  have S' : Span (lensAt A m) (relativeLift (heldLift A) B') p q := ⟨U.s0, U.t1, U.lt, n0.trans U.entry, n1.trans U.exit⟩
  have hoth : ∀ n ∈ lensIdx A, n ≠ m → (lensAt A n).traversal (relativeLift (heldLift A) B').packedLine =
      (lensAt A n).traversal (relativeLift (heldLift A) B).packedLine := fun n hn hne => by
    have hn1 := (lensAt_spec hn).1
    exact hsame _ hn1.1 hn1.2 fun e => hne (lensAt_injOn A hn hm (e.trans hd'.symm))
  refine ⟨φ' p, φ' q, (hc'.mφ U.s0).1, hc'.mono U.s0 U.t1 U.lt, (hc'.mφ U.t1).2, N78_Myu.chord_plane hB'.lifts.2.1 hl.1 (hB'.cross l ⟨hl, hs⟩) U hc', ?_, ?_, ?_⟩
  · refine N78_Myu.exit_tail hW hm hB hB' (fun n hn => ?_) S S' hc hc'
    refine (hoth n hn.1 fun e2 => ?_).symm
    rw [e2] at hn
    exact later_asymm hB hn hn
  · have h1 := N78_Myw.init (F := A) (B := B) (B' := B') hW hB.lifts hB'.lifts (i := ⟨m, hm⟩) S S' fun n hn => (hoth n n.2 fun e2 => hn (Subtype.ext e2)).symm
    rw [h1, ← N47_3Fin.trace_part _ le_rfl (hc'.mφ U.s0).1 (hc'.mφ U.s0).2]
    exact N78_Myw.part_trace hc' U.s0
  · intro v hv hp
    have hvI : v ∈ I := ⟨(hc'.mφ U.t1).1.trans hv.1, hv.2⟩
    rw [← hc'.φψ v hvI, hc'.run _ (hc'.mψ hvI)] at hp
    have h1 := (N78_Mze.moving_time hB'.lifts hl U (hc'.mψ hvI) hp).2
    have h2 := hc'.mono (hc'.mψ hvI) U.t1 h1
    rw [hc'.φψ v hvI] at h2
    exact absurd hv.1 (not_le.2 h2)

/-- **A time of the chord is a time of the path.** -/
theorem cut_map {X M : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) (hX : X.trace ⊆ closure half) {t : ℝ} (ht : t ∈ I)
    {p q : ℝ} (hpq : p ≤ q) (hM : X.map f = M.part p q) (hn : (M.part p q).Nontrivial) :
    ∃ s ∈ Icc p q, M.run s = f (X.run t) ∧ M.part p s = (X.part 0 t).map f ∧ M.part s q = (X.part t 1).map f := by
  have hK := N78_Myu.shut_compact
  have p1 := N78_Myu.part_sub hX le_rfl ht.1 ht.2
  have p2 := N78_Myu.part_sub hX ht.1 ht.2 le_rfl
  have rs := fun (c : Curve) (a b : ℝ) => N47_3Fin.run_part_zero c a b
  have rf := fun (c : Curve) (a b : ℝ) => N47_3Fin.run_part_one c a b
  have ms : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map f).start = f c.start := fun hc => N7_4.start_map_of_continuousOn hK hc hf
  have mf : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map f).finish = f c.finish := fun hc => N7_4.finish_map_of_continuousOn hK hc hf
  have e1 : X.map f = ((X.part 0 t).map f).join ((X.part t 1).map f) := by
    conv_lhs => rw [← N60_4Fin.part_all X, ← N60_4Fin.join_adj X ht.1 ht.2]
    exact N7_4.map_join_eq hK p1 p2 hf (by rw [rf, rs])
  obtain ⟨θ, hθ, e0, e2⟩ := N60_4Fin.join_split (X := (X.part 0 t).map f) (Y := (X.part t 1).map f) (by rw [mf p1, ms p2, rf, rs])
  rw [← e1, hM] at e2 e0
  obtain ⟨s, hs, e4, e3, -⟩ := N47_3Fin.cut_common (X := M) (Y := M.part p q) (a := p) (a' := q) (b := 0) (b' := 1) zero_le_one hpq
    (N60_4Fin.part_all _).symm (by rw [N60_4Fin.part_all]; exact hn) hθ
  rw [e2] at e3
  rw [e0] at e4
  exact ⟨s, hs, by rw [← rs M s q, e3, ms p2, rs], e4, e3⟩

/-- **The two lines are one curve**, for a time `s` at which the path is cut (`N78_Myu.line_eq` with the time given). -/
theorem line_at {X L Cn M : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) (hX : X.trace ⊆ closure half) (hL : L.trace ⊆ closure half)
    {t t' τ : ℝ} (h0 : 0 < t) (h1 : t < t') (h2 : t' ≤ 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (hJ : L.part τ 1 = X.part t t') (hC : Cn = X.part t' 1)
    {s q : ℝ} (hsq : s ≤ q) (hq : q ≤ 1) (e3 : M.part s q = (X.part t 1).map f) :
    ((L.part 0 τ).map f).join (M.part s 1) = ((L.join Cn).map f).join (M.part q 1) := by
  have hK := N78_Myu.shut_compact
  have t1 : t ≤ 1 := h1.le.trans h2
  have p2 := N78_Myu.part_sub hX h0.le t1 le_rfl
  have p5 := N78_Myu.part_sub hL le_rfl hτ.1 hτ.2
  have rs := fun (c : Curve) (a b : ℝ) => N47_3Fin.run_part_zero c a b
  have rf := fun (c : Curve) (a b : ℝ) => N47_3Fin.run_part_one c a b
  have ms : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map f).start = f c.start := fun hc => N7_4.start_map_of_continuousOn hK hc hf
  have mf : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map f).finish = f c.finish := fun hc => N7_4.finish_map_of_continuousOn hK hc hf
  have j1 : (L.part 0 τ).finish = (X.part t 1).start := by rw [rf, rs, ← rs L τ 1, hJ, rs]
  have e5 : L.join Cn = (L.part 0 τ).join (X.part t 1) := by
    have j2 : (X.part t t').finish = Cn.start := by rw [hC, rf, rs]
    have j3 : (L.part 0 τ).finish = (X.part t t').start := by rw [← hJ, rf, rs]
    conv_lhs => rw [← N60_4Fin.part_all L, ← N60_4Fin.join_adj L hτ.1 hτ.2, hJ]
    rw [N8_2Fin.join_assoc' j3 j2, hC, N60_4Fin.join_adj X h1.le h2]
  rw [e5, N7_4.map_join_eq hK p5 p2 hf j1, ← e3, N8_2Fin.join_assoc' ?_ (by rw [rf, rs]), N60_4Fin.join_adj M hsq hq]
  rw [e3, mf p5, ms p2, j1]

/-- A first piece of a chord which meets `W` at its end only: so does the piece of the path. -/
theorem end_only {X M : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) (hXs : X.Simple) (hX : X.trace ⊆ closure half) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) {r u : ℝ} (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ 1) (hsf : M.start ≠ M.finish) (hM : M.part r u = (X.part 0 t).map f) {W : Set Sph}
    (hoff : ∀ v ∈ Ico 0 t, f (X.run v) ∉ W) {v : ℝ} (hv : v ∈ Icc r u) (hW : M.run v ∈ W) : v = u := by
  rcases hru.eq_or_lt with rfl | hlt
  · exact le_antisymm hv.2 hv.1
  set c := X.part 0 t with hc
  have hcs : c.trace ⊆ closure half := N78_Myu.part_sub hX le_rfl h0.le h1
  have hcS : c.Simple := N43_4Fin.part_simple hXs h0 h1
  have hct : c.trace = X.run '' Icc 0 t := N47_3Fin.trace_part _ le_rfl h0.le h1
  have hc1 : c.run 1 = X.run t := N47_3Fin.run_part_one _ _ _
  obtain ⟨φ₁, H₁⟩ := N62_7Fin.exists_clocked (F := f ∘ c.run) (hf.comp (N17_2Window.continuous_run c).continuousOn fun s hs => hcs ⟨s, hs, rfl⟩)
  obtain ⟨φ₂, H₂⟩ := N62_7Fin.exists_clocked (F := fun s => M.run (r + (u - r) * s)) ((N17_2Window.continuous_run M).comp (by fun_prop)).continuousOn
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have k1 : ∀ s ∈ Icc (0 : ℝ) 1, (c.map f).run (φ₁ s) = f (c.run s) := fun s hs => H₁.run s hs
  have k2 : ∀ s ∈ Icc (0 : ℝ) 1, (c.map f).run (φ₂ s) = M.run (r + (u - r) * s) := fun s hs => by rw [← hM]; exact H₂.run s hs
  have key : ∀ ρ ∈ Icc (0 : ℝ) 1, (c.map f).run ρ ∈ W → ρ = 1 := fun ρ hρ h => by
    obtain ⟨b, hb, rfl⟩ := H₁.surj hρ
    rw [k1 b hb] at h
    obtain ⟨w, hw, ew⟩ : c.run b ∈ X.run '' Icc 0 t := hct ▸ ⟨b, hb, rfl⟩
    rcases hw.2.eq_or_lt with e | e
    · rw [e, ← hc1] at ew
      rw [← hcS m1 hb ew, H₁.one]
    · rw [← ew] at h
      exact (hoff w ⟨hw.1, e⟩ h).elim
  have hpos : 0 < u - r := sub_pos.2 hlt
  set a := (v - r) / (u - r) with ha
  have hva : r + (u - r) * a = v := by rw [ha]; field_simp; ring
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hv.1) hpos.le, (div_le_one hpos).2 (by linarith [hv.2])⟩
  have hφ : φ₂ a = 1 := key _ (H₂.maps haI) (by rw [k2 a haI, hva]; exact hW)
  by_contra hne
  have hvu := lt_of_le_of_ne hv.2 hne
  obtain ⟨w, hw1, hw2, hw3⟩ := N38_1Fin.no_pause hsf (s := ⟨v, hr.trans hv.1, hv.2.trans hu⟩) (t := ⟨u, hr.trans hru, hu⟩) hvu
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at hw3
  refine hw3 ?_
  have hw1' : v ≤ (w : ℝ) := hw1
  have hw2' : (w : ℝ) ≤ u := hw2
  set b := ((w : ℝ) - r) / (u - r) with hb
  have hwb : r + (u - r) * b = w := by rw [hb]; field_simp; ring
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hv.1]) hpos.le, (div_le_one hpos).2 (by linarith)⟩
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hpos.le
  have hφb : φ₂ b = 1 := le_antisymm (H₂.maps hbI).2 (hφ ▸ H₂.mono haI hbI hab)
  show M.run w = M.run v
  rw [← hwb, ← k2 b hbI, hφb, ← hφ, k2 a haI, hva]

/-- **The arrival.** -/
theorem arrive_at {X M : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) (hXs : X.Simple) (hX : X.trace ⊆ closure half) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) {r u : ℝ} (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ 1) (hsf : M.start ≠ M.finish) (hM : M.part r u = (X.part 0 t).map f) {W : Set Sph}
    (hoff : ∀ v ∈ Ico 0 t, f (X.run v) ∉ W) (hpast : ∀ v ∈ Icc 0 r, M.run v ∉ W) (hend : M.run u ∈ W) :
    M.firstTime {M.run u} = u ∧ ∀ v ∈ Ico 0 u, M.run v ∉ W := by
  have huI : u ∈ I := ⟨hr.trans hru, hu⟩
  have h2 : ∀ v ∈ Ico 0 u, M.run v ∉ W := fun v hv h => by
    rcases le_total v r with h3 | h3
    · exact hpast v ⟨hv.1, h3⟩ h
    · exact hv.2.ne (end_only hf hXs hX h0 h1 hr hru hu hsf hM hoff ⟨h3, hv.2.le⟩ h)
  obtain ⟨a1, a2, a3⟩ := N78_Mwd.firstTime_spec (M := M) (p := M.run u) ⟨u, huI, rfl⟩
  refine ⟨le_antisymm (a3 u huI rfl) (le_of_not_gt fun h => h2 _ ⟨a1.1, h⟩ (by rw [a2]; exact hend)), h2⟩

end IGBlueprint.Lib.N78_Mzy
