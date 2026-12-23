import IGBlueprint.Lib.N53_1FinKLog

/-!
# Node 53.1, `HostStep`: the ray of a mark in the disk up to its landing

`M` is a compact set of points of the closed half-plane which does not contain the opening `0` (it will be the common part of the past and the future of the
mark). If each point of the ray inside the disk is over `M`, then the ray is over `M` up to the time when it merges with the wall of its angle, and the
merging point is on the side of this wall: `Pln.land`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap turn
open IGBlueprint.Lib.N28_4Fin (Nice pos crv Ridge Mat CR)
open IGBlueprint.Lib.N29_11Fin (line prj Alt)
open IGBlueprint.Lib.N32_1Fin (World pth alt_symm)
open InteractingSLE.WangWu (jordanIn)

namespace Pln
variable {k : ℝ} {E E' : ℂ → PlaneRay} {S : Set ℂ} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {z u : ℂ}
variable (G : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u)
include G

omit G in
theorem pt_cl' {ζ : ℂ} (h : ζ ∈ closure H) : pt ζ ∈ closure half := map_mem_closure OnePoint.continuous_coe h fun w hw => ⟨w, hw, rfl⟩

/-- The chart in the logarithmic plane. -/
theorem lm_pk {x : Sph} (h : x ∈ closure half) : l.chart x = pt (pk (unpack (l.chart x))) := (N48_4Fin.lens_point G.val G.cpt h).1.symm

theorem lm_cont : ContinuousOn l.liftMap (closure H) :=
  (N48_4Fin.lens_cont G.val G.cpt).comp OnePoint.continuous_coe.continuousOn fun _ h => pt_cl' h

theorem lm_inj' {x y : Sph} (hx : x ∈ closure half) (hy : y ∈ closure half) (e : unpack (l.chart x) = unpack (l.chart y)) : x = y :=
  G.val.2.2.2.1.injOn hx hy (by rw [G.lm_pk hx, G.lm_pk hy, e])

theorem lm_inj : InjOn l.liftMap (closure H) := fun _ hx _ hy e => OnePoint.coe_injective (G.lm_inj' (pt_cl' hx) (pt_cl' hy) e)

theorem lm_bij : BijOn l.liftMap H (points l.dom) := by
  have h := G.val.1.2.2.1
  refine ⟨fun w hw => ?_, G.lm_inj.mono subset_closure, fun w hw => ?_⟩
  · obtain ⟨x, hx, e⟩ := h.mapsTo ⟨w, hw, rfl⟩
    have h1 : x = l.liftMap w := OnePoint.coe_injective e
    exact h1 ▸ hx
  · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h.surjOn ⟨w, hw, rfl⟩
    exact ⟨x, hx, OnePoint.coe_injective e⟩

/-- The line of the other wall. -/
def oth (_ : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u) (s : Side) : ℝ → ℂ := s.select A.pos P.pos

/-- **The real points of the side `s` go to the wall of this side only.** -/
theorem lm_real (s : Side) {x : ℝ} (hx : 0 < s.sign * x) : l.liftMap x ∈ range (G.own s) ∧ l.liftMap x ∉ range (G.oth s) := by
  obtain ⟨b1, b2⟩ := N48_1Fin.banks_of G.str.la G.str.lc G.str.h1 G.val G.wal G.C G.dom
  have h0 : l.chart (realPt x) ∈ bank l.chart s := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have h1 : l.chart (realPt x) = pt (pk (l.liftMap x)) := G.lm_pk (pt_cl' (N29_7Fin.ofReal_clH x))
  cases s
  · rw [b2] at h0
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h0
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨G.C.t0.trans_lt ht.1, ht.2.trans_le G.C.t1⟩
    have e2 : lineArc P.pos t = pk (l.liftMap x) := OnePoint.coe_injective (e.trans h1)
    refine ⟨⟨lt t, pk_injective ((lineArc_mid ht').symm.trans e2)⟩, ?_⟩
    rintro ⟨r, hr⟩
    refine G.str.free_c G.C t ht (N29_8Geo.il r) (Ioo_subset_Icc_self (N29_8Geo.il_mem r)) ?_
    rw [e2, lineArc_mid (N29_8Geo.il_mem r), N29_8Geo.lt_il]; exact congrArg pk hr
  · rw [b1] at h0
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h0
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨G.C.s0.trans_lt ht.1, ht.2.trans_le G.C.s1⟩
    have e2 : lineArc A.pos t = pk (l.liftMap x) := OnePoint.coe_injective (e.trans h1)
    refine ⟨⟨lt t, pk_injective ((lineArc_mid ht').symm.trans e2)⟩, ?_⟩
    rintro ⟨r, hr⟩
    refine G.C.free t ht (N29_8Geo.il r) (Ioo_subset_Icc_self (N29_8Geo.il_mem r)) ?_
    rw [e2, lineArc_mid (N29_8Geo.il_mem r), N29_8Geo.lt_il]; exact congrArg pk hr.symm

theorem opening : pt (lineArc A.pos s₀) = l.chart (pt 0) ∧ pt (lineArc A.pos s₁) = l.chart pole := by
  obtain ⟨e0, e1, -⟩ := N48_1Fin.ends_of G.str.la G.str.lc G.str.h1 G.val G.wal G.C G.dom
  exact ⟨e0.symm, e1.symm⟩

theorem s1_lt : s₁ < 1 := by
  refine (mem_Ioo_of_Diam (f := A.pos) G.C.s1I ?_).2
  have h : pt (lineArc A.pos s₁) = pt (pk (unpack (l.chart pole))) := G.opening.2.trans (G.lm_pk N48_4Fin.pole_mem)
  rw [OnePoint.coe_injective h]; exact pk_mem _

theorem dom_off (s : Side) {w : ℂ} (hw : w ∈ points l.dom) : w ∉ range (G.own s) := by
  have h := G.dom_gap hw
  rintro ⟨t, rfl⟩
  cases s
  · exact (range_notMem_sides G.str.lc t).2 h.2
  · exact (range_notMem_sides G.str.la t).1 h.1

/-- A ray which obeys the rules of the world. -/
theorem rule (s : Side) {r t : ℝ} (h : G.ray s r = G.wall s t) : CR (G.ray s) (G.wall s) r t := by
  cases s
  · exact G.W.cL _ G.hu _ G.hz _ _ h
  · exact G.W.cR _ G.hu _ G.hz _ _ h

theorem rule' (s : Side) {r t : ℝ} (h : G.wall s t = G.ray s r) : CR (G.wall s) (G.ray s) t r := by
  cases s
  · exact G.W.cL _ G.hz _ G.hu _ _ h
  · exact G.W.cR _ G.hz _ G.hu _ _ h

/-- **The least merging times.** -/
theorem least (s : Side) : ∃ T t, Mat (G.ray s) (G.wall s) T t ∧ ∀ s' t', Mat (G.ray s) (G.wall s) s' t' → T ≤ s' ∧ t ≤ t' := by
  cases s
  · exact N28_4Fin.exists_least (G.ridge .left) (G.ridge_w .left) G.ne (G.W.neL _ G.hu _ G.hz G.ne) (G.W.neL _ G.hz _ G.hu G.ne.symm) (G.W.mL _ G.hu _ G.hz)
  · exact N28_4Fin.exists_least (G.ridge .right) (G.ridge_w .right) G.ne (G.W.neR _ G.hu _ G.hz G.ne) (G.W.neR _ G.hz _ G.hu G.ne.symm)
      (G.W.mR _ G.hu _ G.hz)

variable {s : Side} {b : ℝ → ℂ}

/-- A lift does not run on the other wall. -/
theorem no_oth (h : G.Lft s b) {p r : ℝ} (hpr : p < r) : ¬ b '' Icc p r ⊆ range (G.oth s) := by
  have hv : prj z b = G.ray s := funext h.val
  cases s
  · show ¬ _ ⊆ range A.pos
    rw [G.eA]; exact G.W.sw.noRun G.hu G.hz b h.cont hv _ p r hpr
  · show ¬ _ ⊆ range P.pos
    rw [G.eP]; exact G.W.noRun G.hu G.hz b h.cont hv _ p r hpr

/-- **A lift which runs on its own wall has merged.** -/
theorem merged (h : G.Lft s b) {p r : ℝ} (hpr : p < r) (hr : b '' Icc p r ⊆ range (G.own s)) : ∃ s' ≤ r, ∃ t', Mat (G.ray s) (G.wall s) s' t' := by
  have hv : prj z b = G.ray s := funext h.val
  have hw : prj z (G.own s) = G.wall s := funext (G.exp_own s)
  obtain ⟨t, ht, t', e, h1⟩ := N29_11Fin.exists_run (G.line_own s) h.cont (z := z) (by rw [hv]; exact (G.ridge s).arc) hpr hr
  rw [hv, hw] at h1
  have e1 : G.wall s t' = G.ray s t := by rw [← G.exp_own, e, h.val]
  rcases h1 with h1 | h1
  · exact ⟨t, ht.2, t', N28_4Fin.mat_of_rule (G.ridge s) (G.ridge_w s) (fun _ _ => G.rule s) h1.symm⟩
  · exact absurd h1 (G.rule' s e1).norev

/-- A path in the closed cell which is off the cell is on one of the walls. -/
theorem on_wall (s : Side) {w : ℂ} (hw : pk w ∈ closure (jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁))) (hd : w ∉ points l.dom) :
    w ∈ range (G.own s) ∨ w ∈ range (G.oth s) := by
  rw [InteractingSLE.WangWu.closure_jordanIn (G.str.jor G.C)] at hw
  have key : w ∈ range A.pos ∨ w ∈ range P.pos := by
    rcases hw with hw | ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · exact absurd (by rw [G.dom]; exact hw) hd
    · have hy' := mem_Ioo_of_Diam (f := A.pos) (G.C.sIcc hy) (by rw [e]; exact pk_mem _)
      exact .inl ⟨lt y, pk_injective ((lineArc_mid hy').symm.trans e)⟩
    · have hy' := mem_Ioo_of_Diam (f := P.pos) (G.C.tIcc hy) (by rw [e]; exact pk_mem _)
      exact .inr ⟨lt y, pk_injective ((lineArc_mid hy').symm.trans e)⟩
  cases s
  · exact key.symm
  · exact key

/-- **The ray is over `M` up to its merging time**, and it lands on the side of its angle. -/
theorem land (h : G.Lft s b) {M : Set ℂ} (hM : IsCompact M) (hMH : M ⊆ closure H) (h0 : (0 : ℂ) ∉ M)
    (hin : ∀ r, b r ∈ points l.dom → ∃ ζ ∈ M, l.liftMap ζ = b r) {T t : ℝ} (hT : Mat (G.ray s) (G.wall s) T t)
    (hl : ∀ s' t', Mat (G.ray s) (G.wall s) s' t' → T ≤ s' ∧ t ≤ t') :
    (∀ r ≤ T, ∃ ζ ∈ M, l.liftMap ζ = b r) ∧ ∃ p : ℝ, 0 < s.sign * p ∧ (p : ℂ) ∈ M ∧ l.liftMap p = b T := by
  have hgc : IsClosed {r | b r ∈ l.liftMap '' M} := ((hM.image_of_continuousOn (G.lm_cont.mono hMH)).isClosed).preimage h.cont
  obtain ⟨r₀, hr₀⟩ := eventually_atBot.1 h.bot
  have key : ∀ r ≤ T, b r ∈ l.liftMap '' M := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₁, hr₁, hn₁⟩ := hcon
    -- the first visit of an end
    obtain ⟨T', hT', he, hcl⟩ := N63_5Fin.first_end G.str G.C G.s1_lt h.cont (r₀ := r₀) (subset_closure (by have := hr₀ r₀ le_rfl; rw [G.dom] at this; exact this))
      h.up h.dn h.top
    have hn' : b T' ∉ l.liftMap '' M := by
      rintro ⟨ζ, hζ, e⟩
      have h1 : l.chart (pt ζ) = pt (pk (b T')) := by rw [G.lm_pk (pt_cl' (hMH hζ))]; exact congrArg (fun w => pt (pk w)) e
      obtain ⟨o1, o2⟩ := G.opening
      rcases he with he | he
      · rw [he, o1] at h1
        have h2 := G.val.2.2.2.1.injOn (pt_cl' (hMH hζ)) N8_2Fin.zero_mem h1
        exact h0 (OnePoint.coe_injective h2 ▸ hζ)
      · rw [he, o2] at h1
        exact OnePoint.coe_ne_infty _ (G.val.2.2.2.1.injOn (pt_cl' (hMH hζ)) N48_4Fin.pole_mem h1)
    have good0 : ∀ r ≤ r₀, b r ∈ l.liftMap '' M := fun r hr => hin r (hr₀ r hr)
    -- the first bad time
    set r₂ := min r₁ T' with hr₂
    have hn₂ : b r₂ ∉ l.liftMap '' M := by
      rcases min_choice r₁ T' with h1 | h1 <;> rw [hr₂, h1]
      exacts [hn₁, hn']
    set N : Set ℝ := {r | r ≤ r₂ ∧ b r ∉ l.liftMap '' M} with hN
    have hNb : BddBelow N := ⟨r₀, fun r hr => (not_le.1 fun h1 => hr.2 (good0 r h1)).le⟩
    have hNn : N.Nonempty := ⟨r₂, le_rfl, hn₂⟩
    set a := sInf N with ha
    have hag : ∀ r < a, b r ∈ l.liftMap '' M := fun r hr => by
      by_contra h1
      rcases le_or_gt r r₂ with h2 | h2
      · exact absurd (csInf_le hNb ⟨h2, h1⟩) (not_le.2 hr)
      · exact absurd (csInf_le hNb ⟨le_rfl, hn₂⟩) (not_le.2 (h2.trans hr))
    have haG : b a ∈ l.liftMap '' M := by
      have h1 : a ∈ closure (Iio a) := by rw [closure_Iio]; exact self_mem_Iic
      exact closure_minimal (fun r hr => hag r hr) hgc h1
    have har : a < r₂ := by
      obtain ⟨r, hr, -⟩ := exists_lt_of_csInf_lt hNn (show sInf N < a + 1 by linarith)
      refine lt_of_le_of_ne (csInf_le hNb ⟨le_rfl, hn₂⟩) fun h1 => hn₂ (h1 ▸ haG)
    obtain ⟨r₃, hr₃, hr₃'⟩ := exists_lt_of_csInf_lt hNn har
    have h3a : a ≤ r₃ := csInf_le hNb hr₃
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hgc.isOpen_compl r₃ hr₃.2
    set r₄ := min (r₃ + ε / 2) r₂ with hr₄
    have h34 : r₃ < r₄ := lt_min (by linarith) hr₃'
    have h4T : r₄ ≤ r₂ := min_le_right _ _
    have hr0a : r₀ ≤ a := le_csInf hNn fun r hr => (not_le.1 fun h1 => hr.2 (good0 r h1)).le
    have hbad : ∀ r ∈ Icc r₃ r₄, b r ∈ range (G.own s) ∨ b r ∈ range (G.oth s) := fun r hr => by
      refine G.on_wall s (hcl r ⟨hr0a.trans (h3a.trans hr.1), hr.2.trans (h4T.trans (min_le_right _ _))⟩) fun h1 => ?_
      refine hB (a := r) ?_ (hin r h1)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2, min_le_left (r₃ + ε / 2) r₂]
    -- an interval on the own wall
    obtain ⟨p, r, hpr, hsub, hrun⟩ : ∃ p r, p < r ∧ Icc p r ⊆ Icc r₃ ((r₃ + r₄) / 2) ∧ b '' Icc p r ⊆ range (G.own s) := by
      have hm : r₃ < (r₃ + r₄) / 2 := by linarith
      obtain ⟨_, ⟨r₅, hr₅, rfl⟩, hn₅⟩ := not_subset.1 (G.no_oth h hm)
      have hO : IsClosed (range (G.oth s)) := by
        have h1 : ∀ {f : ℝ → ℂ}, ProperLine f → IsClosed (range f) := fun hf => by
          rw [← compl_compl (range _), ← hf.sides'.2.2.2.1]
          exact (hf.sides'.1.union hf.sides'.2.1).isClosed_compl
        cases s
        · exact h1 G.str.la
        · exact h1 G.str.lc
      obtain ⟨ε', hε', hB'⟩ := Metric.isOpen_iff.1 (hO.isOpen_compl.preimage h.cont) r₅ hn₅
      rcases hr₅.2.lt_or_eq with h5 | h5
      · refine ⟨r₅, min (r₅ + ε' / 2) ((r₃ + r₄) / 2), lt_min (by linarith) h5, Icc_subset_Icc hr₅.1 (min_le_right _ _), ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        have hr' : r ≤ (r₃ + r₄) / 2 := hr.2.trans (min_le_right _ _)
        refine (hbad r ⟨hr₅.1.trans hr.1, by linarith⟩).resolve_right fun h6 => hB' (a := r) ?_ h6
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hr.1, hr.2.trans (min_le_left _ _)]
      · refine ⟨max r₃ (r₅ - ε' / 2), r₅, max_lt (by linarith) (by linarith), Icc_subset_Icc (le_max_left _ _) hr₅.2, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        have hr' : r₃ ≤ r := (le_max_left _ _).trans hr.1
        refine (hbad r ⟨hr', by linarith [hr.2]⟩).resolve_right fun h6 => hB' (a := r) ?_ h6
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hr.2, (le_max_right _ _).trans hr.1]
    obtain ⟨s', hs', t', hm'⟩ := G.merged h hpr hrun
    have h6 : r ≤ (r₃ + r₄) / 2 := (hsub ⟨hpr.le, le_rfl⟩).2
    linarith [(hl s' t' hm').1, min_le_left r₁ T']
  refine ⟨key, ?_⟩
  obtain ⟨ζ, hζ, e⟩ := key T le_rfl
  obtain ⟨F, hF⟩ := h.fol T t hT
  have hown : b T ∈ range (G.own s) := ⟨_, (hF ⟨T, self_mem_Ici⟩).symm⟩
  have hζH : ζ ∉ H := fun h1 => G.dom_off s (G.lm_bij.mapsTo h1) (e ▸ hown)
  have him : 0 ≤ ζ.im := N29_7Fin.mem_clH.1 (hMH hζ)
  have hre : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by
    rw [Complex.ofReal_im]; exact le_antisymm (not_lt.1 hζH) him)
  refine ⟨ζ.re, ?_, hre ▸ hζ, hre ▸ e⟩
  have hne : ζ.re ≠ 0 := fun h1 => h0 (by rw [hre, h1, Complex.ofReal_zero] at hζ; exact hζ)
  by_contra hn
  have h2 : 0 < s.opp.sign * ζ.re := by
    have h3 : s.sign * ζ.re ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hne
    have h4 := lt_of_le_of_ne (not_lt.1 hn) h3
    revert h4; cases s <;> simp only [Side.opp, Side.sign] <;> intro h4 <;> linarith
  have h5 := (G.lm_real s.opp h2).2
  rw [← hre, e] at h5
  refine h5 ?_
  cases s <;> exact hown

end Pln
end IGBlueprint.Lib.N53_1Fin
