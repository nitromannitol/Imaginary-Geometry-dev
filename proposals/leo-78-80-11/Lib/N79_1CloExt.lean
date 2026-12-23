import IGBlueprint.Lib.N79_1PosInsLoc
import IGBlueprint.Lib.N79_1PosIdn
import IGBlueprint.Lib.N79_1CloRay
import IGBlueprint.Lib.N79_1CloPts

/-!
# Node 79.1, `RayStep`, the lemma of curves: two curves which run together go on together

`go_prefix`, `go_on`: a simple curve begins with a piece of `S`; simple pieces do not branch, `S` is simple near each time and does not end in
the set where the curve runs. Then the whole curve is a piece of `S`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N79_1Pos (further_of_noBranch run_common part_of_run)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

attribute [-instance] curveTopology

/-- A curve which is simple up to `q` and near `q` is simple up to a later time. -/
theorem inj_more {S : Curve} (hS : LocSimple S) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hi : InjOn S.run (Icc 0 q)) :
    ∃ b, q < b ∧ b < 1 ∧ InjOn S.run (Icc 0 b) := by
  obtain ⟨d, hd, hd'⟩ := hS q hq
  have hcomp : IsCompact (S.run '' Icc 0 (q - d)) := isCompact_Icc.image (N17_2Window.continuous_run S)
  have hnot : S.run q ∉ S.run '' Icc 0 (q - d) := by
    rintro ⟨x, hx, e⟩
    have := hi ⟨hx.1, by linarith [hx.2]⟩ ⟨hq.1.le, le_rfl⟩ e
    linarith [hx.2]
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run S).continuousAt.eventually (hcomp.isClosed.isOpen_compl.mem_nhds hnot))
  set e := min (ε / 2) (min d ((1 - q) / 2)) with he
  have he0 : 0 < e := lt_min (by linarith) (lt_min hd (by linarith [hq.2]))
  have he1 : e ≤ ε / 2 := min_le_left _ _
  have he2 : e ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ (1 - q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have key : ∀ x ∈ Icc (0:ℝ) (q + e), ∀ y ∈ Icc (0:ℝ) (q + e), x < y → S.run x ≠ S.run y := by
    intro x hx y hy hxy e1
    rcases le_or_gt y q with h | h
    · exact hxy.ne (hi ⟨hx.1, hxy.le.trans h⟩ ⟨hy.1, h⟩ e1)
    · rcases le_or_gt x (q - d) with h' | h'
      · exact h1 (y := y) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hy.2]) ⟨x, ⟨hx.1, h'⟩, e1⟩
      · exact hxy.ne (hd' ⟨h'.le, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ e1)
  refine ⟨q + e, by linarith, by linarith [hq.2], fun x hx y hy e1 => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e1 (key x hx y hy h)
  · exact h
  · exact absurd e1.symm (key y hy x hx h)

/-- **The curves go on together**, from the start. -/
theorem go_prefix {A S : Curve} (hA : A.Simple) (hS : LocSimple S) {y q : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) (hq : q ∈ Ioc (0:ℝ) 1)
    (he : A.part 0 y = S.part 0 q) (hn : ∀ b ∈ Ioc (0:ℝ) 1, (S.part 0 b).Simple → NoBranch A (S.part 0 b)) {D : Set Sph}
    (hD : A.trace ⊆ D) (hf : S.finish ∉ D) : ∃ b ∈ Ioc (0:ℝ) 1, S.part 0 b = A := by
  set c := q / y with hc
  have hcp : 0 < c := div_pos hq.1 hy.1
  set M : Set ℝ := {t | t ∈ Icc y 1 ∧ c * t ≤ 1 ∧ ∀ s ∈ Icc (0:ℝ) t, A.run s = S.run (c * s)} with hM
  have hyM : y ∈ M := by
    refine ⟨⟨le_rfl, hy.2⟩, by rw [hc, div_mul_cancel₀ _ hy.1.ne']; exact hq.2, fun s hs => ?_⟩
    have h := run_common ⟨hy.1.le, hy.2⟩ ⟨hq.1.le, hq.2⟩ he (s := s / y) ⟨div_nonneg hs.1 hy.1.le, (div_le_one hy.1).2 hs.2⟩
    rw [mul_div_cancel₀ _ hy.1.ne'] at h
    rw [h]; congr 1; rw [hc]; field_simp
  have hbd : BddAbove M := ⟨1, fun t ht => ht.1.2⟩
  set τ := sSup M with hτ
  have hτ1 : τ ∈ Icc y 1 := ⟨le_csSup hbd hyM, csSup_le ⟨_, hyM⟩ fun t ht => ht.1.2⟩
  have hτp : 0 < τ := hy.1.trans_le hτ1.1
  have hlt : ∀ s ∈ Ico (0 : ℝ) τ, A.run s = S.run (c * s) := by
    intro s hs'
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨_, hyM⟩ hs'.2
    exact ht.2.2 s ⟨hs'.1, hst.le⟩
  have hcτ : c * τ ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hcp]
    exact csSup_le ⟨_, hyM⟩ fun t ht => by rw [le_div_iff₀ hcp, mul_comm]; exact ht.2.1
  have hAc := N17_2Window.continuous_run A
  have hSc := N17_2Window.continuous_run S
  have hτS : A.run τ = S.run (c * τ) := by
    have hcl : IsClosed {s : ℝ | A.run s = S.run (c * s)} := isClosed_eq hAc (hSc.comp (continuous_const.mul continuous_id))
    have : τ ∈ closure (Ico (0 : ℝ) τ) := by rw [closure_Ico hτp.ne]; exact ⟨hτp.le, le_rfl⟩
    exact closure_minimal hlt hcl this
  have hall : ∀ s ∈ Icc (0 : ℝ) τ, A.run s = S.run (c * s) := fun s hs => by
    rcases hs.2.eq_or_lt with h | h
    · rw [h]; exact hτS
    · exact hlt s ⟨hs.1, h⟩
  rcases hτ1.2.eq_or_lt with h1 | h1
  · -- the whole curve
    refine ⟨c, ⟨hcp, by rwa [h1, mul_one] at hcτ⟩, ?_⟩
    have h2 := part_of_run (A := A) (G := S) hτp.le hall
    rw [h1, mul_one, N1_1.part_zero_one] at h2
    exact h2.symm
  · exfalso
    set q₁ := c * τ with hq₁
    have hq1 : 0 < q₁ := mul_pos hcp hτp
    have hq2 : q₁ < 1 := by
      refine lt_of_le_of_ne hcτ fun e => hf ?_
      show S.run 1 ∈ D
      rw [← e, ← hτS]; exact hD ⟨τ, ⟨hτp.le, hτ1.2⟩, rfl⟩
    have hinj : InjOn S.run (Icc 0 q₁) := by
      have hs : ∀ v ∈ Icc (0:ℝ) q₁, v / c ∈ Icc (0:ℝ) τ ∧ c * (v / c) = v := fun v hv =>
        ⟨⟨div_nonneg hv.1 hcp.le, (div_le_iff₀ hcp).2 (by rw [mul_comm]; exact hv.2)⟩, mul_div_cancel₀ _ hcp.ne'⟩
      intro v hv w hw e
      obtain ⟨a1, a2⟩ := hs v hv
      obtain ⟨b1, b2⟩ := hs w hw
      rw [← a2, ← b2, ← hall _ a1, ← hall _ b1] at e
      have := hA ⟨a1.1, a1.2.trans hτ1.2⟩ ⟨b1.1, b1.2.trans hτ1.2⟩ e
      rw [← a2, ← b2, this]
    obtain ⟨b, hb1, hb2, hb⟩ := inj_more hS ⟨hq1, hq2⟩ hinj
    have hb0 : 0 < b := hq1.trans hb1
    have hbI : b ∈ Icc (0:ℝ) 1 := ⟨hb0.le, hb2.le⟩
    set S' := S.part 0 b with hS'
    have hrun : ∀ s ∈ Icc (0:ℝ) 1, S'.run s = S.run (b * s) := fun s hs => N48_3Fin.part_run S hbI hs
    have hSs : S'.Simple := fun v hv w hw e => by
      rw [hrun v hv, hrun w hw] at e
      exact mul_left_cancel₀ hb0.ne' (hb ⟨mul_nonneg hb0.le hv.1, mul_le_of_le_one_right hb0.le hv.2⟩
        ⟨mul_nonneg hb0.le hw.1, mul_le_of_le_one_right hb0.le hw.2⟩ e)
    set c' := c / b with hc'
    have hbc : b * c' = c := mul_div_cancel₀ _ hb0.ne'
    have hcp' : 0 < c' := div_pos hcp hb0
    have hu1 : c' * τ < 1 := by rw [hc', div_mul_eq_mul_div, div_lt_one hb0]; exact hb1
    have hrun' : ∀ s ∈ Icc (0:ℝ) τ, A.run s = S'.run (c' * s) := fun s hs => by
      rw [hrun _ ⟨mul_nonneg hcp'.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hcp'.le).trans hu1.le⟩, ← mul_assoc, hbc]
      exact hall s hs
    have hcom := part_of_run (A := A) (G := S') hτp.le hrun'
    obtain ⟨t', ht', u', hu', h3⟩ := further_of_noBranch hA hSs ⟨hτp, h1⟩ ⟨mul_pos hcp' hτp, hu1⟩ hcom le_rfl hτp h1 le_rfl le_rfl
      (mul_pos hcp' hτp) hu1 le_rfl (by rw [N1_1.part_zero_one, N1_1.part_zero_one]; exact hn b ⟨hb0, hb2.le⟩ hSs)
    have ht0 : 0 < t' := hτp.trans ht'.1
    have hu0 : 0 < u' := (mul_pos hcp' hτp).trans hu'.1
    have hr : τ / t' ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hτp.le ht0.le, (div_le_one ht0).2 ht'.1.le⟩
    have h4 := run_common ⟨ht0.le, ht'.2⟩ ⟨hu0.le, hu'.2⟩ h3 hr
    rw [mul_div_cancel₀ _ ht0.ne', hrun' τ ⟨hτp.le, le_rfl⟩] at h4
    have h5 := hSs ⟨(mul_pos hcp' hτp).le, hu1.le⟩ ⟨mul_nonneg hu0.le hr.1, (mul_le_of_le_one_right hu0.le hr.2).trans hu'.2⟩ h4
    have h6 : u' = c' * t' := by
      field_simp at h5
      exact h5.symm
    have hmem : t' ∈ M := by
      refine ⟨⟨hτ1.1.trans ht'.1.le, ht'.2⟩, ?_, fun s hs => ?_⟩
      · rw [← hbc, mul_assoc, ← h6]
        exact (mul_le_of_le_one_right hb0.le hu'.2).trans hb2.le
      · have hs' : s / t' ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 ht0.le, (div_le_one ht0).2 hs.2⟩
        have h7 := run_common ⟨ht0.le, ht'.2⟩ ⟨hu0.le, hu'.2⟩ h3 hs'
        rw [mul_div_cancel₀ _ ht0.ne', h6, mul_assoc, mul_div_cancel₀ _ ht0.ne', hrun _ ⟨mul_nonneg hcp'.le hs.1, ?_⟩, ← mul_assoc, hbc] at h7
        · exact h7
        · exact (mul_le_mul_of_nonneg_left hs.2 hcp'.le).trans (h6 ▸ hu'.2)
    exact absurd (le_csSup hbd hmem) (not_le.2 ht'.1)

/-! ### Clocks of parts -/

/-- The clock of the part of `S` between `a` and `b`, at the times of `S`. -/
structure PClk (S : Curve) (a b : ℝ) (k : ℝ → ℝ) : Prop where
  mono : StrictMonoOn k (Icc a b)
  left : k a = 0
  right : k b = 1
  mem : ∀ x ∈ Icc a b, k x ∈ Icc (0:ℝ) 1
  surj : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ σ ∈ Icc (k x) (k y), ∃ x' ∈ Icc x y, k x' = σ
  run : ∀ x ∈ Icc a b, (S.part a b).run (k x) = S.run x
  part : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → (S.part a b).part (k x) (k y) = S.part x y

theorem part_clock {S : Curve} (hS : LocSimple S) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ k, PClk S a b k := by
  have h0 : 0 < b - a := sub_pos.2 hab
  -- no stop
  have hne : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ v ∈ Icc x y, ∃ w ∈ Icc x y, S.run v ≠ S.run w := fun x y hx hxy hy => by
    obtain ⟨d, hd, hi⟩ := hS ((x + y) / 2) ⟨by linarith, by linarith⟩
    have h1 : 0 < min d ((y - x) / 2) := lt_min hd (by linarith)
    have h2 := min_le_left d ((y - x) / 2)
    have h3 := min_le_right d ((y - x) / 2)
    refine ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, (x + y) / 2 + min d ((y - x) / 2), ⟨by linarith, by linarith⟩, fun e => ?_⟩
    have := hi ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e
    linarith
  set P : RawCurve := partOf S.rep a b with hP
  have hex : ∀ x ∈ Icc a b, N43_1Fin.ex P ((x - a) / (b - a)) = S.run x := fun x hx => by
    have hm : (x - a) / (b - a) ∈ unitInterval := ⟨div_nonneg (by linarith [hx.1]) h0.le, (div_le_one h0).2 (by linarith [hx.2])⟩
    rw [hP, N43_1Fin.ex_partOf _ hm, N43_1Fin.run_ex]
    congr 1; field_simp; ring
  have hL : 0 < Curve.clock P 1 := by
    obtain ⟨v, hv, w, hw, h1⟩ := hne a b ha hab hb
    rw [← hex v hv, ← hex w hw] at h1
    exact N43_1Fin.clock_pos_of_ne h1
  have hc : S.part a b = Curve.ofRaw P := part_eq_partOf S a b
  have hmem : ∀ x ∈ Icc a b, (x - a) / (b - a) ∈ unitInterval := fun x hx =>
    ⟨div_nonneg (by linarith [hx.1]) h0.le, (div_le_one h0).2 (by linarith [hx.2])⟩
  have hle : ∀ {x y : ℝ}, x ≤ y → (x - a) / (b - a) ≤ (y - a) / (b - a) := fun h => div_le_div_of_nonneg_right (by linarith) h0.le
  have hrun : ∀ x ∈ Icc a b, (S.part a b).run (phr P ((x - a) / (b - a))) = S.run x := fun x hx => by
    rw [hc, ← hex x hx]; exact run_phr hL _
  refine ⟨fun x => phr P ((x - a) / (b - a)), fun x hx y hy hxy => ?_, ?_, ?_, fun x _ => phr_mem _ _, ?_, hrun, ?_⟩
  · refine lt_of_le_of_ne (monotone_phr _ (hle hxy.le)) fun e => ?_
    have e : phr P ((x - a) / (b - a)) = phr P ((y - a) / (b - a)) := e
    obtain ⟨v, hv, w, hw, h1⟩ := hne x y (ha.trans hx.1) hxy (hy.2.trans hb)
    have hcon : ∀ v ∈ Icc x y, S.run v = S.run x := fun v hv => by
      have hvm : v ∈ Icc a b := ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
      rw [← hrun v hvm, ← hrun x hx, le_antisymm (e ▸ monotone_phr P (hle hv.2)) (monotone_phr P (hle hv.1))]
    exact h1 ((hcon v hv).trans (hcon w hw).symm)
  · show phr P ((a - a) / (b - a)) = 0
    rw [sub_self, zero_div, phr_zero hL]
  · show phr P ((b - a) / (b - a)) = 1
    rw [div_self h0.ne', phr_one hL]
  · intro x hx y hy hxy σ hσ
    obtain ⟨s, hs, e⟩ := N43_1Fin.exists_phr hL (hle hxy) hσ
    have h1 : a + (b - a) * s ∈ Icc x y := by
      constructor
      · have := (div_le_iff₀ h0).1 hs.1; linarith [mul_comm s (b - a)]
      · have := (le_div_iff₀ h0).1 hs.2; linarith [mul_comm s (b - a)]
    refine ⟨a + (b - a) * s, h1, ?_⟩
    show phr P ((a + (b - a) * s - a) / (b - a)) = σ
    rw [show (a + (b - a) * s - a) / (b - a) = s by field_simp; ring, e]
  · intro x hx y hy hxy
    show (S.part a b).part (phr P ((x - a) / (b - a))) (phr P ((y - a) / (b - a))) = S.part x y
    rw [hc, part_ofRaw hL (hmem x hx) (hmem y hy) (hle hxy)]
    refine N1_2.ofFun_congr fun r hr => ?_
    have hm : x + (y - x) * r ∈ Icc a b := ⟨by nlinarith [hr.1, hx.1, hr.2, hy.2], by nlinarith [hr.1, hx.1, hr.2, hy.2]⟩
    rw [← hex _ hm]
    show N43_1Fin.ex P _ = _
    congr 1; field_simp; ring

theorem locSimple_of_simple {C : Curve} (h : C.Simple) : LocSimple C := fun q hq =>
  ⟨min q (1 - q), lt_min hq.1 (by linarith [hq.2]), (show InjOn C.run (Icc 0 1) from h).mono
    (Icc_subset_Icc (by linarith [min_le_left q (1 - q)]) (by linarith [min_le_right q (1 - q)]))⟩

theorem PClk.loc {S : Curve} {a b : ℝ} {k : ℝ → ℝ} (h : PClk S a b k) (hS : LocSimple S) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    LocSimple (S.part a b) := by
  intro q hq
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨x, hx, rfl⟩ := h.surj a ma b mb hab.le q (by rw [h.left, h.right]; exact Ioo_subset_Icc_self hq)
  have hx1 : a < x := (h.mono.lt_iff_lt ma hx).1 (by rw [h.left]; exact hq.1)
  have hx2 : x < b := (h.mono.lt_iff_lt hx mb).1 (by rw [h.right]; exact hq.2)
  obtain ⟨d, hd, hi⟩ := hS x ⟨ha.trans_lt hx1, hx2.trans_le hb⟩
  set l := max a (x - d) with hl
  set u := min b (x + d) with hu
  have hl1 : l < x := max_lt hx1 (by linarith)
  have hu1 : x < u := lt_min hx2 (by linarith)
  have ml : l ∈ Icc a b := ⟨le_max_left _ _, hl1.le.trans hx.2⟩
  have mu : u ∈ Icc a b := ⟨hx.1.trans hu1.le, min_le_left _ _⟩
  have h1 := h.mono ml hx hl1
  have h2 := h.mono hx mu hu1
  refine ⟨min (k x - k l) (k u - k x), lt_min (by linarith) (by linarith), ?_⟩
  have key : ∀ σ ∈ Icc (k x - min (k x - k l) (k u - k x)) (k x + min (k x - k l) (k u - k x)), ∃ y ∈ Icc l u, k y = σ := fun σ hσ =>
    h.surj l ml u mu (hl1.trans hu1).le σ ⟨by linarith [hσ.1, min_le_left (k x - k l) (k u - k x)],
      by linarith [hσ.2, min_le_right (k x - k l) (k u - k x)]⟩
  intro σ hσ ρ hρ e
  obtain ⟨y, hy, rfl⟩ := key σ hσ
  obtain ⟨w, hw, rfl⟩ := key ρ hρ
  rw [h.run y ⟨ml.1.trans hy.1, hy.2.trans mu.2⟩, h.run w ⟨ml.1.trans hw.1, hw.2.trans mu.2⟩] at e
  have hsub : Icc l u ⊆ Icc (x - d) (x + d) := Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  rw [hi (hsub hy) (hsub hw) e]

end IGBlueprint.Lib.N79_1Clo
