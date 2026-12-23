import IGBlueprint.Lib.N27_3K7Def
import IGBlueprint.Lib.N27_5FinFresh
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinMove

/-!
# Node 27.3, piece K7G: the cut before a fresh contact

`crv_eq`, `trace_eq`, `exit_off`: the ray with number `n` read as a passage. `exists_cuts`: two rays which run through
one common fresh piece before the contact are cut in the sense of `Cuts` at one point of this piece, in a disc
around the contact which their earlier pasts do not meet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3K7G

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K7
open IGBlueprint.Lib.N28_2Fin (IsPath Fine Fol low_alive isClosed_earlier injOn_fresh earlier_mono localArc_cont)
open IGBlueprint.Lib.N27_5Fin (fresh_mem mem_earlier)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

variable {k θ : ℝ} {U : Window} {z : ℂ} {γ : Ray} {n : ℕ} {s t T : ℝ}

theorem crv_eq (h : Fine (around U z) γ) (ht : t ≤ Ray.endTime (around U z) γ n) :
    crv z (γ n) t = (Passage.ray U z γ k θ).pos t := by
  have h1 := h.pos_eq (p := .flow k 0 0) (θ := θ) (j := 0) (t := t) ⟨n, ht⟩
  rw [(h.walks.read ht).2] at h1
  exact h1.symm

theorem crv_cont (h : Fine (around U z) γ) (n : ℕ) : Continuous (crv z (γ n)) :=
  (h.walks.continuous_η n).add continuous_const

theorem pos_ne (h : Fine (around U z) γ) (ht : t ∈ Alive (around U z) γ) :
    (Passage.ray U z γ k θ).pos t ≠ z := by
  have h1 := h.pos_eq (p := .flow k 0 0) (θ := θ) (j := 0) ht
  intro h2
  rw [show (Passage.ray U z γ k θ).pos t = _ from h1] at h2
  exact h.ne_zero ht (by simpa using h2)

theorem trace_eq (h : Fine (around U z) γ) (hT : T ≤ Ray.endTime (around U z) γ n) :
    (fun w => w + z) '' (γ n).trace T = insert z ((Passage.ray U z γ k θ).pos '' Iic T) := by
  show (fun w => w + z) '' insert 0 ((γ n).η '' Iic T) = _
  rw [image_insert_eq, zero_add, image_image]
  congr 1
  exact image_congr fun y hy => crv_eq h (le_trans hy hT)

/-- After its last time the ray with number `n` stays off its window. -/
theorem exit_off (h : Fine (around U z) γ) (ht : Ray.endTime (around U z) γ n ≤ t) :
    (γ n).η t ∉ points (lev U z n) := by
  have h1 : (γ n).η t = (γ n).η (Ray.endTime (around U z) γ n) := by
    have h2 := congrFun (congrArg PlaneRay.η (h.walks.frozen n)) t
    rw [← h2]
    show (γ n).η (min _ t) = _
    rw [min_eq_left ht]
  rw [h1]
  exact (h.walks.cons n).1.1

/-- Large windows contain a compact set and the ray up to a live time. -/
theorem eventually_level (h : Fine (around U z) γ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U)
    (ht : t ∈ Alive (around U z) γ) :
    ∀ᶠ n in atTop, t < Ray.endTime (around U z) γ n ∧ ∀ w, w + z ∈ K → w ∈ points (lev U z n) := by
  have hmono : Monotone fun n => points (exhauster (around U z) n) := monotone_nat_of_le_succ h.walks.nested
  set K' : Set ℂ := (fun w => w - z) '' K with hK'
  have hc : IsCompact K' := hK.image (by fun_prop)
  have hsub : K' ⊆ ⋃ n, points (exhauster (around U z) n) := by
    rw [h.cover]
    rintro _ ⟨w, hw, rfl⟩
    exact (N28_2Fin.points_around' U z).2 (by simpa using hKU hw)
  obtain ⟨n₁, h1⟩ := hc.elim_directed_cover _ (fun n => (exhauster (around U z) n).isOpen) hsub
    hmono.directed_le
  obtain ⟨n₂, h2⟩ := h.walks.level ht
  filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₂] with n k1 k2
  exact ⟨h2.trans_le (h.walks.past k2).1, fun w hw => hmono k1 (h1 ⟨w + z, hw, by simp⟩)⟩

/-- A fresh visit is a new point. -/
theorem fresh_new {a : Passage} (h : a.fresh s) {u : ℝ} (hu : u ∈ a.I) (hus : u < s) : a.pos u ≠ a.pos s :=
  fun he => h.2.2 (Ioi u) (Ioi_mem_nhds hus)
    (subset_closure ⟨u, ⟨⟨hu, hus.le⟩, fun h0 => lt_irrefl u h0⟩, he⟩)

/-- A fresh visit is off the closed earlier past. -/
theorem fresh_off_earlier {a : Passage} (h : a.fresh s) {u : ℝ} (hus : u < s) : a.pos s ∉ a.earlier u := by
  have h0 : a.I ∩ Iic u ⊆ (a.I ∩ Iic s) \ Ioi u := fun y hy =>
    ⟨⟨hy.1, le_trans hy.2 hus.le⟩, fun h0 => lt_irrefl u (lt_of_lt_of_le h0 hy.2)⟩
  exact fun he => h.2.2 (Ioi u) (Ioi_mem_nhds hus) (closure_mono (image_mono h0) he)

/-- The first exit from a disc, read as `cutT`. -/
theorem cutT_eq {e : PlaneRay} {V : Window} {b : ℚ × ℚ × ℚ} {q : ℚ} (hq : (q : ℝ) ≤ T)
    (h1 : crv z e T ∉ rb b) (h2 : ∀ y, (q : ℝ) ≤ y → y < T → crv z e y ∈ rb b) (hT : T < e.exitTime V) :
    T = cutT V z b q e := by
  have h3 : sInf {t | (q : ℝ) ≤ t ∧ e.η t + z ∉ rb b} = T :=
    IsLeast.csInf_eq ⟨⟨hq, h1⟩, fun y hy => by
      by_contra h
      exact hy.2 (h2 y hy.1 (not_le.1 h))⟩
  unfold cutT
  rw [h3, min_eq_left hT.le]

/-- The first exit of a path from an open set. -/
theorem first_exit {α : ℝ → ℂ} {O : Set ℂ} {p r : ℝ} (hO : IsOpen O) (hpr : p ≤ r)
    (hc : ContinuousOn α (Icc p r)) (hp : α p ∈ O) (hr : α r ∉ O) :
    ∃ T ∈ Ioc p r, α T ∉ O ∧ ∀ y ∈ Ico p T, α y ∈ O := by
  set Z : Set ℝ := Icc p r ∩ α ⁻¹' Oᶜ with hZ
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl) inter_subset_left
  have h1 := hZc.sInf_mem ⟨r, ⟨hpr, le_rfl⟩, hr⟩
  refine ⟨sInf Z, ⟨lt_of_le_of_ne h1.1.1 fun h => h1.2 (h ▸ hp), h1.1.2⟩, h1.2, fun y hy => ?_⟩
  by_contra h2
  exact absurd (csInf_le hZc.bddBelow ⟨⟨hy.1, hy.2.le.trans h1.1.2⟩, h2⟩) (not_le.2 hy.2)

variable {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {γ : Fin 2 → Ray}

/-- **The cut before a fresh contact.** -/
theorem exists_cuts (hf : ∀ i, Fine (around U (z i)) (γ i)) {a b : Passage}
    (ha : a = Passage.ray U (z 0) (γ 0) k (θ 0)) (hb : b = Passage.ray U (z 1) (γ 1) k (θ 1))
    {p q p' q' u₁ : ℝ} {ρ : ℝ → ℝ} (fa : a.freshInterval p q) (fb : b.freshInterval p' q') (hu : p < u₁)
    (hus : u₁ < s) (hsq : s < q) (hu' : p' < ρ u₁) (hsq' : ρ s < q') (hF : Fol a.pos b.pos u₁ s ρ) :
    ∃ (n : ℕ) (c d : ℚ × ℚ × ℚ) (Q : Fin 2 → ℚ) (T : Fin 2 → ℝ), Cuts U z n c d Q (fun i => γ i n) T ∧
      T 0 ∈ Ioo u₁ s ∧ T 1 = ρ (T 0) ∧ s < Ray.endTime (around U (z 0)) (γ 0) n ∧
      (∀ y ∈ Icc (T 0) s, a.pos y ∈ rb d) := by
  have pa : IsPath a := ha ▸ (hf 0).isPath
  have pb : IsPath b := hb ▸ (hf 1).isPath
  have aI : a.I = Alive (around U (z 0)) (γ 0) := by rw [ha]; rfl
  have bI : b.I = Alive (around U (z 1)) (γ 1) := by rw [hb]; rfl
  have hρm : ∀ y ∈ Icc u₁ s, ρ y ∈ Icc (ρ u₁) (ρ s) := fun y hy =>
    ⟨hF.mono.monotoneOn ⟨le_rfl, hus.le⟩ hy hy.1, hF.mono.monotoneOn hy ⟨hus.le, le_rfl⟩ hy.2⟩
  have ma : ∀ y ∈ Icc u₁ s, y ∈ Icc p q := fun y hy => ⟨hu.le.trans hy.1, hy.2.trans hsq.le⟩
  have mb : ∀ y ∈ Icc u₁ s, ρ y ∈ Icc p' q' := fun y hy =>
    ⟨hu'.le.trans (hρm y hy).1, (hρm y hy).2.trans hsq'.le⟩
  have ms : s ∈ Icc u₁ s := ⟨hus.le, le_rfl⟩
  have fs := fa.2.2 s (ma s ms)
  have ft := fb.2.2 (ρ s) (mb s ms)
  have hsI := fresh_mem fs
  have htI := fresh_mem ft
  have ia := injOn_fresh fa
  have hst : b.pos (ρ s) = a.pos s := hF.pos s ms
  have hc : ContinuousAt a.pos s := localArc_cont (pa.arc s hsI)
  -- the large disc
  set O : Set ℂ := (a.earlier u₁)ᶜ ∩ (b.earlier (ρ u₁))ᶜ ∩ {z 0}ᶜ ∩ {z 1}ᶜ ∩ points U with hO
  have hOo : IsOpen O := (((isClosed_earlier.isOpen_compl.inter isClosed_earlier.isOpen_compl).inter
    isOpen_compl_singleton).inter isOpen_compl_singleton).inter U.isOpen
  have hsO : a.pos s ∈ O := by
    refine ⟨⟨⟨⟨fresh_off_earlier fs hus, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← hst]
      exact fresh_off_earlier ft (hF.mono ⟨le_rfl, hus.le⟩ ms hus)
    · rw [ha]; exact pos_ne (hf 0) (aI ▸ hsI)
    · rw [← hst, hb]; exact pos_ne (hf 1) (bI ▸ htI)
    · rw [ha]
      have h1 := (hf 0).walks.pos_mem (aI ▸ hsI)
      rw [show (Passage.ray U (z 0) (γ 0) k (θ 0)).pos s = _ from (hf 0).pos_eq (aI ▸ hsI)]
      exact (N28_2Fin.points_around' U (z 0)).1 h1
  obtain ⟨d, hsd, hdO⟩ := exists_rb hOo hsO
  have hdo : IsOpen (rb d) := isOpen_ball
  have hdO' : rb d ⊆ O := subset_closure.trans hdO
  -- a short piece inside the large disc
  obtain ⟨u₂, hu₂, h2⟩ : ∃ u₂ ∈ Ioo u₁ s, ∀ y ∈ Icc u₂ s, a.pos y ∈ rb d := by
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (hdo.mem_nhds hsd))
    refine ⟨max ((u₁ + s) / 2) (s - ε / 2), ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith)
      (by linarith)⟩, fun y hy => h3 ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, le_max_right ((u₁ + s) / 2) (s - ε / 2)]
  -- the small disc around an earlier point
  set w := (u₂ + s) / 2 with hw
  have w1 : u₂ < w := by linarith [hu₂.2]
  have w2 : w < s := by linarith [hu₂.2]
  have mw : w ∈ Icc u₁ s := ⟨(hu₂.1.trans w1).le, w2.le⟩
  have hws : a.pos w ≠ a.pos s := fun he => w2.ne (ia (ma w mw) (ma s ms) he)
  obtain ⟨c, hwc, hcO⟩ := exists_rb (hdo.inter (isOpen_compl_singleton (x := a.pos s)))
    (show a.pos w ∈ rb d ∩ {a.pos s}ᶜ from ⟨h2 w ⟨w1.le, w2.le⟩, hws⟩)
  have hco : IsOpen (rb c) := isOpen_ball
  -- the rational times
  obtain ⟨q₀, hq₀, h3⟩ : ∃ q₀ : ℚ, (q₀ : ℝ) ∈ Ioo w s ∧ ∀ y ∈ Icc w (q₀ : ℝ), a.pos y ∈ rb c := by
    have h4 : ContinuousAt a.pos w := localArc_cont (pa.arc w (fa.2.1 (ma w mw)))
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 (h4.eventually (hco.mem_nhds hwc))
    obtain ⟨q₀, h6, h7⟩ := exists_rat_btwn (show w < min s (w + ε) from lt_min w2 (by linarith))
    refine ⟨q₀, ⟨h6, h7.trans_le (min_le_left _ _)⟩, fun y hy => h5 ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2, h7.trans_le (min_le_right s (w + ε))]
  have mq : (q₀ : ℝ) ∈ Icc u₁ s := ⟨mw.1.trans hq₀.1.le, hq₀.2.le⟩
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn (hF.mono mw mq hq₀.1)
  -- the first exit
  obtain ⟨s', hs', h4⟩ : ∃ s' ∈ Ioo (q₀ : ℝ) s, a.pos s' ∉ rb c := by
    have h5 : ∀ᶠ y in 𝓝 s, a.pos y ∈ (closure (rb c))ᶜ :=
      hc.eventually (isClosed_closure.isOpen_compl.mem_nhds fun h => (hcO h).2 rfl)
    obtain ⟨y, h6, h7⟩ := ((h5.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hq₀.2)).exists
    exact ⟨y, h7, fun h => h6 (subset_closure h)⟩
  have hcI : ContinuousOn a.pos (Icc (q₀ : ℝ) s') :=
    (pa.contIcc (fa.2.1 (ma _ mq)) (fa.2.1 (ma s' ⟨mq.1.trans hs'.1.le, hs'.2.le⟩)))
  obtain ⟨T₀, hT₀, h5, h6⟩ := first_exit hco hs'.1.le hcI (h3 _ ⟨hq₀.1.le, le_rfl⟩) h4
  have hTs : T₀ < s := hT₀.2.trans_lt hs'.2
  have hwT : w < T₀ := hq₀.1.trans hT₀.1
  have mT : T₀ ∈ Icc u₁ s := ⟨mw.1.trans hwT.le, hTs.le⟩
  have h7 : ∀ y ∈ Ico w T₀, a.pos y ∈ rb c := fun y hy => by
    rcases le_total y q₀ with h | h
    · exact h3 y ⟨hy.1, h⟩
    · exact h6 y ⟨h, hy.2⟩
  -- the level
  have hKU : closure (rb d) ⊆ points U := fun x hx => (hdO hx).2
  have hK : IsCompact (closure (rb d)) := isBounded_ball.isCompact_closure
  obtain ⟨n, ⟨n1, n2⟩, n3, n4⟩ := ((eventually_level (hf 0) hK hKU (aI ▸ hsI)).and
    (eventually_level (hf 1) hK hKU (bI ▸ htI))).exists
  have ea : ∀ y ≤ s, crv (z 0) (γ 0 n) y = a.pos y := fun y hy => by
    rw [ha]; exact crv_eq (hf 0) (hy.trans n1.le)
  have eb : ∀ y ≤ ρ s, crv (z 1) (γ 1 n) y = b.pos y := fun y hy => by
    rw [hb]; exact crv_eq (hf 1) (hy.trans n3.le)
  have hTρ : ρ T₀ < ρ s := hF.mono mT ms hTs
  have hcut0 : T₀ = cutT (lev U (z 0) n) (z 0) c q₀ (γ 0 n) := by
    refine cutT_eq hT₀.1.le (by rw [ea _ hTs.le]; exact h5) (fun y hy hyT => ?_) (hTs.trans n1)
    rw [ea _ (hyT.trans hTs).le]
    exact h7 y ⟨hq₀.1.le.trans hy, hyT⟩
  have hcut1 : ρ T₀ = cutT (lev U (z 1) n) (z 1) c q₁ (γ 1 n) := by
    refine cutT_eq (hq₁'.le.trans (hF.mono mq mT hT₀.1).le) (by rw [eb _ hTρ.le, hF.pos _ mT]; exact h5)
      (fun y hy hyT => ?_) (hTρ.trans n3)
    rw [eb _ (hyT.trans hTρ).le]
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hwT.le (hF.cont.mono (Icc_subset_Icc mw.1 mT.2))
      ⟨hq₁.le.trans hy, hyT.le⟩
    have mx : x ∈ Icc u₁ s := ⟨mw.1.trans hx.1, hx.2.trans mT.2⟩
    rw [hF.pos _ mx]
    exact h7 x ⟨hx.1, lt_of_le_of_ne hx.2 fun h => hyT.ne (h ▸ rfl)⟩
  have hTd : a.pos T₀ ∈ rb d := h2 T₀ ⟨w1.le.trans hwT.le, hTs.le⟩
  refine ⟨n, c, d, ![q₀, q₁], ![T₀, ρ T₀], ⟨?_, fun x hx => (hcO (subset_closure hx)).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hu₂.1.trans (w1.trans hwT), hTs⟩, rfl, n1, fun y hy => h2 y ⟨(w1.trans hwT).le.trans hy.1, hy.2⟩⟩
  · exact Fin.forall_fin_two.2 ⟨hcut0, hcut1⟩
  · exact Fin.forall_fin_two.2 ⟨n2, n4⟩
  · exact Fin.forall_fin_two.2 ⟨hTs.trans n1, hTρ.trans n3⟩
  · refine Fin.forall_fin_two.2 ⟨fun y (hy : y < T₀) he => ?_, fun y (hy : y < ρ T₀) he => ?_⟩
    · have h8 : crv (z 0) (γ 0 n) y = crv (z 0) (γ 0 n) T₀ := congrArg (· + z 0) he
      rw [ea _ (hy.le.trans hTs.le), ea _ hTs.le] at h8
      refine fresh_new (fa.2.2 _ (ma _ mT)) ?_ hy h8
      rw [aI]; exact low_alive (aI ▸ hsI) (hy.le.trans hTs.le)
    · have h8 : crv (z 1) (γ 1 n) y = crv (z 1) (γ 1 n) (ρ T₀) := congrArg (· + z 1) he
      rw [eb _ (hy.le.trans hTρ.le), eb _ hTρ.le] at h8
      refine fresh_new (fb.2.2 _ (mb _ mT)) ?_ hy h8
      rw [bI]; exact low_alive (bI ▸ htI) (hy.le.trans hTρ.le)
  · show crv (z 0) (γ 0 n) T₀ = crv (z 1) (γ 1 n) (ρ T₀)
    rw [ea _ hTs.le, eb _ hTρ.le, hF.pos _ mT]
  · show crv (z 0) (γ 0 n) T₀ ∈ rb d
    rw [ea _ hTs.le]; exact hTd
  · exact Fin.forall_fin_two.2 ⟨fun h => (hdO' h).1.1.2 rfl, fun h => (hdO' h).1.2 rfl⟩
  · show (fun w => w + z 0) '' (γ 0 n).trace T₀ ∩ rb d = (fun w => w + z 1) '' (γ 1 n).trace (ρ T₀) ∩ rb d
    rw [trace_eq (k := k) (θ := θ 0) (hf 0) (hTs.trans n1).le, trace_eq (k := k) (θ := θ 1) (hf 1) (hTρ.trans n3).le,
      ← ha, ← hb]
    ext x
    constructor
    · rintro ⟨rfl | ⟨y, hy, rfl⟩, hx⟩
      · exact absurd rfl (hdO' hx).1.1.2
      · have hyI : y ∈ a.I := by rw [aI]; exact low_alive (aI ▸ hsI) (le_trans hy hTs.le)
        have h8 : u₁ < y := by
          by_contra h
          exact (hdO' hx).1.1.1.1 (mem_earlier hyI (not_lt.1 h))
        have my : y ∈ Icc u₁ s := ⟨h8.le, le_trans hy hTs.le⟩
        exact ⟨Or.inr ⟨ρ y, hF.mono.monotoneOn my mT hy, hF.pos y my⟩, hx⟩
    · rintro ⟨rfl | ⟨y, hy, rfl⟩, hx⟩
      · exact absurd rfl (hdO' hx).1.2
      · have hyI : y ∈ b.I := by rw [bI]; exact low_alive (bI ▸ htI) (le_trans hy hTρ.le)
        have h8 : ρ u₁ < y := by
          by_contra h
          exact (hdO' hx).1.1.1.2 (mem_earlier hyI (not_lt.1 h))
        obtain ⟨x, hx', rfl⟩ := intermediate_value_Icc mT.1 (hF.cont.mono (Icc_subset_Icc le_rfl mT.2)) ⟨h8.le, hy⟩
        have mx : x ∈ Icc u₁ s := ⟨hx'.1, hx'.2.trans mT.2⟩
        exact ⟨Or.inr ⟨x, hx'.2, (hF.pos x mx).symm⟩, hx⟩

end IGBlueprint.Lib.N27_3K7G
