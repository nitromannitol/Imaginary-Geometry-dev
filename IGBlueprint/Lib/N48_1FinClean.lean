import IGBlueprint.Lib.N48_1FinSmall
import IGBlueprint.Lib.N34_5FinSamWal
import IGBlueprint.Lib.N34_5FinPrjGeo
import IGBlueprint.Lib.N5_2FinI

/-!
# Node 48.1: a lens over a small cell is clean

`clean_lens`: a lens of the past whose domain is a cell in a small open set, away from the two next walls, is clean.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N28_4Fin (Nice pos crv pathX pathX_sig)
open IGBlueprint.Lib.N29_11Fin (line)
open IGBlueprint.Lib.N24_5Ray (sig sig_mem)
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {A : PlaneRay} {z : ℂ}

theorem path_cases {t : ℝ} (ht : t ∈ unitInterval) :
    pathX (pos A z) z t = pt z ∨ pathX (pos A z) z t = pole ∨ ∃ u, t = sig u := by
  rcases ht.1.eq_or_lt with h0 | h0
  · left; rw [← h0]; exact N28_4Fin.pathX_zero
  rcases ht.2.eq_or_lt with h1 | h1
  · right; left; rw [h1]; exact N28_4Fin.pathX_one
  right; right
  refine ⟨Real.log (t / (1 - t)), ?_⟩
  have h2 : 0 < 1 - t := by linarith
  have h3 : Real.exp (Real.log (t / (1 - t))) = t / (1 - t) := Real.exp_log (div_pos h0 h2)
  unfold sig; rw [h3]; field_simp; ring

theorem eta_ne (h : Nice A) (u : ℝ) : A.η u ≠ 0 := (N29_11Fin.logProps h).ne u

theorem branch_eq (h : Nice A) (n : ℤ) : planeBranch z (A.addIndex n).sequence = crv (pos A z) z := h.limitPath n z

/-- A point of the ray which is seen once by the ray is visited once by the path. -/
theorem visits_one (h : Nice A) {s : ℝ} (hs : ∀ u, A.η u = A.η s → u = s) :
    (crv (pos A z) z).visits (pt (A.η s + z)) = 1 := by
  obtain ⟨φ, -, hsur, hr⟩ := N5_2Fin.exists_clock (h.ridge z).cont_path.continuousOn
  have key : ∀ u : unitInterval, pathX (pos A z) z u = pt (A.η s + z) → (u : ℝ) = sig s := by
    intro u hu
    rcases path_cases (A := A) (z := z) u.2 with h1 | h1 | ⟨v, h1⟩
    · rw [h1] at hu
      have := OnePoint.coe_injective hu
      exact absurd (right_eq_add.1 this) (eta_ne h s)
    · rw [h1] at hu; exact absurd hu.symm (OnePoint.coe_ne_infty _)
    · rw [h1, pathX_sig] at hu
      have h2 : A.η v + z = A.η s + z := OnePoint.coe_injective hu
      rw [h1, hs v (add_right_cancel h2)]
  rw [Curve.visits, encard_eq_one]
  refine ⟨φ ⟨sig s, sig_mem s⟩, ?_⟩
  ext t
  constructor
  · rintro ⟨ht, he⟩
    obtain ⟨u, hu⟩ := hsur ⟨t, ht⟩
    have h1 := hr u
    rw [hu] at h1
    have h2 := key u (h1.symm.trans he)
    have h3 : u = ⟨sig s, sig_mem s⟩ := Subtype.ext h2
    rw [mem_singleton_iff, ← h3, hu]
  · rintro rfl
    refine ⟨(φ _).2, ?_⟩
    show (Curve.ofFun _).run _ = _
    rw [hr, pathX_sig]; rfl

theorem trace_cases (h : Nice A) {y : Sph} (hy : y ∈ (crv (pos A z) z).trace) :
    y = pt z ∨ y = pole ∨ ∃ u, y = pt (A.η u + z) := by
  have h1 : (crv (pos A z) z).trace = _ := N5_2.trace_ofFun (h.ridge z).cont_path.continuousOn
  rw [h1] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  rcases path_cases (A := A) (z := z) ht with h2 | h2 | ⟨u, rfl⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨u, pathX_sig u⟩)

variable {B : PlaneRay} {k : ℝ} {n : ℤ} {l : Lens} {s₀ s₁ t₀ t₁ : ℝ} {O : Set ℂ}

/-- The two walls of the past. -/
abbrev lowA (A : PlaneRay) : ℝ → ℂ := line A 0
abbrev upB (B : PlaneRay) (n : ℤ) : ℝ → ℂ := line B (n + 1)

theorem exp_low (h : Nice A) (i : ℤ) (u : ℝ) : Complex.exp (line A i u) = A.η u := by
  have h1 := N31_6Fin.exp_line (v := 0) h i u
  rw [add_zero] at h1
  exact h1.trans (add_zero _)

/-- **A lens over a small cell away from the next walls is clean.** -/
theorem clean_lens (hA : Nice A) (hB : Nice B) (hfg : Below (lowA A) (upB B n)) (hgf : Below (upB B n) (deck 1 ∘ lowA A))
    (C : Cell (lowA A) (upB B n) s₀ s₁ t₀ t₁)
    (hO : closure (jordanIn (loop (lowA A) (upB B n) s₀ s₁ t₀ t₁)) ⊆ pk '' O)
    (hd : ∀ x ∈ O, ∀ y ∈ O, dist x y < 2) (hOA : Disjoint O (range (deck 1 ∘ lowA A)))
    (hOB : Disjoint O (range (deck (-1) ∘ upB B n)))
    (hl : l.atWalls k (A.sequence, (B.addIndex n).sequence) .left) (hs : l.scaled)
    (hdom : points l.dom = pk ⁻¹' jordanIn (loop (lowA A) (upB B n) s₀ s₁ t₀ t₁)) :
    l.cleanLower k z (A.sequence, (B.addIndex n).sequence) := by
  set f := lowA A with hfdef
  set g := upB B n with hgdef
  have hf : ProperLine f := N29_11Fin.properLine hA 0
  have hg : ProperLine g := N29_11Fin.properLine hB (n + 1)
  set a := sheets (Seed.flow k 0 0) (π/2) A.sequence 0 with ha
  set c := sheets (Seed.flow k 0 0) (-π/2) (B.addIndex n).sequence 1 with hc
  have ea : a.pos = f := by
    have := N34_5Fin.sheet_pos hA (Seed.flow k 0 0) (π/2) 0 0
    rwa [N26_1Fin.addIndex_zero, add_zero] at this
  have ec : c.pos = g := N34_5Fin.sheet_pos hB (Seed.flow k 0 0) (-π/2) n 1
  have hinc : l.incident a c := hl.1
  have hv := hinc.1
  have fa : ProperLine a.pos := ea ▸ hf
  have fc : ProperLine c.pos := ec ▸ hg
  have fac : Below a.pos c.pos := by rw [ea, ec]; exact hfg
  have C' : Cell a.pos c.pos s₀ s₁ t₀ t₁ := by rw [ea, ec]; exact C
  have hdom' : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by rw [ea, ec]; exact hdom
  obtain ⟨-, -, hroom⟩ := ends_of fa fc fac hv hinc.2.2 C' hdom'
  obtain ⟨hbr, hbl⟩ := banks_of fa fc fac hv hinc.2.2 C' hdom'
  rw [ea, ec] at hroom
  rw [ea] at hbr
  rw [ec] at hbl
  have hEf : ∀ u, Complex.exp (f u) = A.η u := exp_low hA 0
  have hEg : ∀ u, Complex.exp (g u) = B.η u := exp_low hB (n + 1)
  -- the points of the small set on the walls are on no other sheet
  have hgf' : Below (deck (-1) ∘ g) f := by
    have h1 := N29_9Fin.below_shift hg (N29_2.properLine_deck hf 1) hgf (-1)
    rwa [N29_9Fin.deck_comp, show (1 : ℤ) + -1 = 0 by ring, N29_7Fin.deck_zero_fun] at h1
  have offA : ∀ u, f u ∈ O → ∀ {j : ℤ}, j ≠ 0 → f u ∉ range (deck j ∘ f) ∧ f u ∉ range (deck j ∘ g) := fun u hu j hj =>
    offs hf hg hfg hgf ((hfg.trans hgf).down hf u) (hgf'.up hf u) (Set.disjoint_left.1 hOA hu)
      (Set.disjoint_left.1 hOB hu) hj
  have offB : ∀ u, g u ∈ O → ∀ {j : ℤ}, j ≠ 0 → g u ∉ range (deck j ∘ f) ∧ g u ∉ range (deck j ∘ g) := fun u hu j hj =>
    offs hf hg hfg hgf (hgf.down hg u) ((hgf'.trans hfg).up hg u) (Set.disjoint_left.1 hOA hu)
      (Set.disjoint_left.1 hOB hu) hj
  -- the points of the closed walls
  have val : ∀ {x : Sph} {w : ℂ}, l.chart x = pt (pk w) → l.chartAt z x = pt (Complex.exp w + z) := by
    intro x w h
    show translate z (expPacked (l.chart x)) = _
    rw [h, N34_5FinPrj.expPacked_pk]; rfl
  have wall : ∀ {q : ℝ → ℂ} {x₀ x₁ : ℝ} {s : Side}, ProperLine q → x₀ < x₁ → Icc x₀ x₁ ⊆ Icc (0 : ℝ) 1 →
      lineArc q '' Icc x₀ x₁ ⊆ loop f g s₀ s₁ t₀ t₁ → bank l.chart s = pt '' (lineArc q '' Ioo x₀ x₁) →
      ∀ x ∈ closure s.physicalRay, ∃ u, l.chart x = pt (pk (q u)) ∧ q u ∈ O := by
    intro q x₀ x₁ s hq hlt hsub hloop hb x hx
    have h1 : l.chart x ∈ closure (bank l.chart s) := by
      have hsub' : s.physicalRay ⊆ closure half := by
        rintro _ ⟨r, -, rfl⟩
        exact N4_5.pt_mem_closure_half (by simp)
      have h2 : ContinuousOn l.chart (closure s.physicalRay) :=
        hv.2.2.1.mono (closure_minimal hsub' isClosed_closure)
      exact h2.image_closure ⟨x, hx, rfl⟩
    have h3 : IsClosed (pt '' (lineArc q '' Icc x₀ x₁)) :=
      ((isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hq).mono hsub)).image OnePoint.continuous_coe).isClosed
    have h4 : l.chart x ∈ pt '' (lineArc q '' Icc x₀ x₁) := by
      refine closure_minimal ?_ h3 h1
      rw [hb]; exact image_mono (image_mono Ioo_subset_Icc_self)
    obtain ⟨_, ⟨σ, hσ, rfl⟩, he⟩ := h4
    have h5 : lineArc q σ ∈ pk '' O := by
      refine hO ?_
      rw [InteractingSLE.WangWu.closure_jordanIn (C.jordan hf hg)]
      exact Or.inr (hloop ⟨σ, hσ, rfl⟩)
    obtain ⟨w, hw, hwe⟩ := h5
    have h6 := mem_Ioo_of_Diam (hsub hσ) (hwe ▸ pk_mem w)
    rw [lineArc_mid h6] at hwe
    refine ⟨lt σ, by rw [← he, lineArc_mid h6], ?_⟩
    rw [← pk_injective hwe]; exact hw
  have wr := wall hf C.slt C.sIcc (fun _ h => Or.inl h) hbr
  have wl := wall hg C.tlt C.tIcc (fun _ h => Or.inr h) hbl
  have tl : planeBranch z A.sequence = crv (pos A z) z := by
    have := branch_eq (z := z) hA 0
    rwa [N26_1Fin.addIndex_zero] at this
  have tr : planeBranch z (B.addIndex n).sequence = crv (pos B z) z := branch_eq hB n
  refine ⟨hl, hs, ?_, ?_⟩
  · -- the chart is injective
    intro x hx y hy he
    have hin : ∀ {x}, x ∈ closure half → ∃ w ∈ O, l.chart x = pt (pk w) := fun {x} hx => by
      have h1 := hv.2.2.2.1.mapsTo hx
      rw [hroom] at h1
      obtain ⟨_, h2, h3⟩ := h1
      obtain ⟨w, hw, rfl⟩ := hO h2
      exact ⟨w, hw, h3.symm⟩
    obtain ⟨w, hw, h1⟩ := hin hx
    obtain ⟨w', hw', h2⟩ := hin hy
    rw [val h1, val h2] at he
    have h3 : Complex.exp w = Complex.exp w' := add_right_cancel (OnePoint.coe_injective he)
    obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck h3
    have h4 : j = 0 := by
      by_contra hj0
      have h5 := hd w hw w' hw'
      rw [hj, dist_eq_norm] at h5
      have h6 : deck j w' - w' = ((2 * π * j : ℝ) : ℂ) * Complex.I := by simp only [deck, fullTurn]; push_cast; ring
      rw [h6, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h5
      have h7 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
      nlinarith [Real.pi_gt_three]
    have h5 : w = w' := by rw [hj, h4]; exact congrFun (N29_7Fin.deck_zero_fun (fun _ : ℝ => w')) 0
    exact hv.2.2.2.1.injOn hx hy (by rw [h1, h2, h5])
  · rintro (_ | _)
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨u, h1, h2⟩ := wl x hx
        rw [val h1, hEg]
        show (planeBranch z (B.addIndex n).sequence).visits _ = 1
        rw [tr]
        refine visits_one hB fun u' hu' => ?_
        rw [← hEg, ← hEg] at hu'
        obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck hu'.symm
        by_contra hne
        rcases eq_or_ne j 0 with rfl | hj0
        · exact hne (hg.inj (hj.trans (congrFun (N29_7Fin.deck_zero_fun g) u'))).symm
        · exact (offB u h2 hj0).2 ⟨u', hj.symm⟩
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ hy
        have h0 : l.chart x ∈ bank l.chart .left := ⟨x, hx, rfl⟩
        rw [hbl] at h0
        obtain ⟨_, ⟨τ, hτ, rfl⟩, he⟩ := h0
        have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨C.t0.trans_lt hτ.1, hτ.2.trans_le C.t1⟩
        rw [lineArc_mid hτI] at he
        have h2 : g (lt τ) ∈ O := by
          obtain ⟨u, h3, h4⟩ := wl x (subset_closure hx)
          rw [h3] at he
          rw [pk_injective (OnePoint.coe_injective he)]; exact h4
        rw [val he.symm] at hy
        change _ ∈ (planeBranch z A.sequence).trace at hy
        rw [tl] at hy
        rcases trace_cases hA hy with h3 | h3 | ⟨u, h3⟩
        · have := OnePoint.coe_injective h3
          exact Complex.exp_ne_zero _ (add_eq_right.1 this)
        · exact OnePoint.coe_ne_infty _ h3
        · have h4 : Complex.exp (g (lt τ)) = Complex.exp (f u) := by
            rw [hEf]; exact add_right_cancel (OnePoint.coe_injective h3)
          obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck h4
          rcases eq_or_ne j 0 with rfl | hj0
          · have h5 : g (lt τ) = f u := hj.trans (congrFun (N29_7Fin.deck_zero_fun f) u)
            have h6 : lineArc f (il u) = lineArc g τ := by rw [lineArc_mid (il_mem u), lineArc_mid hτI, lt_il, h5]
            have hu := Ioo_subset_Icc_self (il_mem u)
            have h7 := (contact_lt_iff hf hg hfg C.s0I C.t0I hu (Ioo_subset_Icc_self hτI) C.opening h6).2 hτ.1
            have h8 := (contact_lt_iff hf hg hfg hu (Ioo_subset_Icc_self hτI) C.s1I C.t1I h6 C.closing).2 hτ.2
            exact C.free _ ⟨h7, h8⟩ τ (Ioo_subset_Icc_self hτI) h6
          · exact (offB _ h2 hj0).1 ⟨u, hj.symm⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨u, h1, h2⟩ := wr x hx
        rw [val h1, hEf]
        show (planeBranch z A.sequence).visits _ = 1
        rw [tl]
        refine visits_one hA fun u' hu' => ?_
        rw [← hEf, ← hEf] at hu'
        obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck hu'.symm
        by_contra hne
        rcases eq_or_ne j 0 with rfl | hj0
        · exact hne (hf.inj (hj.trans (congrFun (N29_7Fin.deck_zero_fun f) u'))).symm
        · exact (offA u h2 hj0).1 ⟨u', hj.symm⟩
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ hy
        have h0 : l.chart x ∈ bank l.chart .right := ⟨x, hx, rfl⟩
        rw [hbr] at h0
        obtain ⟨_, ⟨τ, hτ, rfl⟩, he⟩ := h0
        have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨C.s0.trans_lt hτ.1, hτ.2.trans_le C.s1⟩
        have he' := he
        rw [lineArc_mid hτI] at he
        have h2 : f (lt τ) ∈ O := by
          obtain ⟨u, h3, h4⟩ := wr x (subset_closure hx)
          rw [h3] at he
          rw [pk_injective (OnePoint.coe_injective he)]; exact h4
        rw [val he.symm] at hy
        change _ ∈ (planeBranch z (B.addIndex n).sequence).trace at hy
        rw [tr] at hy
        rcases trace_cases hB hy with h3 | h3 | ⟨u, h3⟩
        · have := OnePoint.coe_injective h3
          exact Complex.exp_ne_zero _ (add_eq_right.1 this)
        · exact OnePoint.coe_ne_infty _ h3
        · have h4 : Complex.exp (f (lt τ)) = Complex.exp (g u) := by
            rw [hEg]; exact add_right_cancel (OnePoint.coe_injective h3)
          obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck h4
          rcases eq_or_ne j 0 with rfl | hj0
          · have h5 : f (lt τ) = g u := hj.trans (congrFun (N29_7Fin.deck_zero_fun g) u)
            exact C.free τ hτ (il u) (Ioo_subset_Icc_self (il_mem u)) (by
              rw [lineArc_mid (il_mem u), lineArc_mid hτI, lt_il, h5])
          · exact (offA _ h2 hj0).2 ⟨u, hj.symm⟩

end IGBlueprint.Lib.N48_1Fin
