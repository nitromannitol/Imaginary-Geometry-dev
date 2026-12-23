import IGBlueprint.Lib.N59_1FinRst
import IGBlueprint.Lib.N59_1FinTop

/-!
# Node 47.3: two strands from one interior tip

`Fresh`: from the time `t` on the curve `A` is, in the chart of the domain which remains after the closed set `T`, the path of a sample of a fixed
carrier (`N59_1Fin.Loaded`), and its tip is an interior point. `inner_go`: two simple curves which arrive together at an interior point and have there
fresh strands with the same weights at the tip go on together. The coordinate change of the two charts is holomorphic near the tip; the
heights exclude a turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real ComplexOrder

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest diskCodeValid ChartCodeGood openingWord)
open IGBlueprint.Lib.N62_4ChartLaw (gauss primCode logCode)
open QuantumZipper (Hbar)

/-- From the time `t` to the time `q` the curve is the path of a sample in `C` with the word `w`, in the chart of the domain which remains after
`T`. The tip `a` has one preimage, and near `a` this domain is the complement of `T`. -/
def Fresh (C : Set Sample) (k : ℝ) (g : HField) (r : ℝ) (T : Set ℂ) (A : Curve) (t q : ℝ) (a : ℂ) (w : Word) : Prop :=
  ∃ (f : ℂ → ℂ) (θ : ℂ → ℝ) (c : Curve) (h : HField) (F : SphereMap),
    Slit r T a f θ ∧ (w, (c, h)) ∈ C ∧ h = coordField hWin f θ (chi k) g ∧ c.start = pt 0 ∧
    c.trace ⊆ closure half ∧ (∀ z ∈ Hbar, F (pt z) = pt (f z)) ∧ ContinuousOn F (closure half) ∧ InjOn F c.trace ∧
    c.map F = A.part t q ∧ (∀ x : ℝ, f x = a → x = 0) ∧ ∃ δ > 0, ∀ z ∈ ball a δ, z ∉ T → z ∈ f '' H

variable {k : ℝ} {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {g : HField} {r r' ρ a₀ b₀ t v p q : ℝ} {A B : Curve} {T T' : Set ℂ} {a : ℂ} {w₁ w₂ : Word}

theorem chi_pos' (hk : flowing k) : 0 < chi k := by
  have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  unfold chi QuantumZipper.chiC
  rw [sub_pos, div_lt_div_iff₀ two_pos h1, h2]
  linarith [hk.2]

theorem fold_ball {z : ℂ} {s : ℝ} (hz : z ∈ ball (0 : ℂ) s) : fold z ∈ ball (0 : ℂ) s := by
  have h := fold_dist z 0
  rw [fold_zero] at h
  exact h.trans_lt hz

/-- **The first chart runs near the tip over the domain of the second chart.** -/
theorem over_tip {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} (hA : Slit r T a fA θA) (hB : Slit r' T' a fB θB) (ha : a ∈ H) (hρ : 0 < ρ)
    (hT : ∀ z ∈ ball a ρ, z ∈ T ↔ z ∈ T') (hcov : ∃ δ > 0, ∀ z ∈ ball a δ, z ∉ T' → z ∈ fB '' H) :
    ∃ s > 0, Over fA fB (ball 0 s) := by
  obtain ⟨δ, hδ, hcov⟩ := hcov
  have ha' : 0 < a.im := ha
  -- a small ball
  have hc : ContinuousAt (fun z => fA (fold z)) 0 := (cont_fold hA.plate).continuousAt
  have h0 : fA (fold 0) = a := by rw [fold_zero, hA.tip]
  have hm : ball a (min (min ρ δ) a.im) ∈ 𝓝 (fA (fold 0)) := by rw [h0]; exact ball_mem_nhds _ (lt_min (lt_min hρ hδ) ha')
  obtain ⟨s, hs, hb⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds hm)
  have key : ∀ z ∈ ball (0 : ℂ) s, z ∈ Hbar → fA z ∈ ball a ρ ∧ fA z ∈ ball a δ ∧ fA z ∈ H := fun z hz h => by
    have h1 : fA (fold z) ∈ ball a (min (min ρ δ) a.im) := hb hz
    rw [fold_of h, mem_ball, lt_min_iff, lt_min_iff] at h1
    refine ⟨h1.1.1, h1.1.2, ?_⟩
    have h2 : |(fA z - a).im| < a.im := (Complex.abs_im_le_norm _).trans_lt (by rw [← Complex.dist_eq]; exact h1.2)
    rw [Complex.sub_im, abs_lt] at h2
    show 0 < (fA z).im
    linarith [h2.1]
  refine ⟨s, hs, isOpen_ball, fun z hz => ?_, fun z hz h => ?_, fun x hx h => ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.1 hz
  · have h1 : IsPreconnected (fA '' (ball 0 s ∩ H)) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ (hA.plate.cont.mono fun w hw => H_sub hw.2)
    have hoff : ∀ z ∈ ball (0 : ℂ) s, z ∈ H → fA z ∉ T' := fun z hz h h2 =>
      hA.disj z h ((hT _ (key z hz (H_sub h)).1).2 h2)
    refine hB.grab h1 ?_ ?_ ⟨_, mem_image_of_mem _ ⟨hz, h⟩, hcov _ (key z hz (H_sub h)).2.1 (hoff z hz h)⟩ (mem_image_of_mem _ ⟨hz, h⟩)
    · rintro _ ⟨u, hu, rfl⟩; exact hA.plate.up hu.2
    · rintro _ ⟨u, hu, rfl⟩; exact hoff u hu.1 hu.2
  · obtain ⟨k1, -, k3⟩ := key x hx (real_mem x)
    have h1 : fA x ∈ T := by
      rcases eq_or_ne x 0 with h2 | h2
      · rw [h2, Complex.ofReal_zero, hA.tip]; exact hA.mem
      · obtain ⟨σ, hσ⟩ := N42_1Fin.exists_side h2
        refine (hA.bd σ x hσ).resolve_right fun h3 => ?_
        have : 0 < (fA x).im := k3
        rw [h3.1] at this; exact lt_irrefl _ this
    obtain ⟨u, hu, e⟩ := h
    exact hB.disj u hu (e ▸ (hT _ k1).1 h1)

/-- **Two strands from one interior tip go on together.** -/
theorem inner_go (hk : flowing k) (hC : Loaded k C G Q E) (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hm : Meet A B t v) (ha : a ∈ H) (hρ : 0 < ρ)
    (hT : ∀ z ∈ ball a ρ, z ∈ T ↔ z ∈ T') (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1) (hcum : ∀ s : Side, w₁.cum s 0 = w₂.cum s 0)
    (RA : Fresh C k g r T A t q a w₁) (RB : Fresh C k g r' T' B v p a w₂) : Ahead A B t v := by
  have hW : openingWord w₁ = openingWord w₂ := by unfold N62_4.openingWord; rw [hcum, hcum]
  have hrun : A.run t = B.run v := hm.run
  obtain ⟨a₀, ha₀, b₀, hb₀, h⟩ := hm
  obtain ⟨fA, θA, c₁, h₁, F₁, tA, mA, eA, sA, trA, FA, cA, iA, pA, -, -⟩ := RA
  obtain ⟨fB, θB, c₂, h₂, F₂, tB, mB, eB, sB, trB, FB, cB, iB, pB, uB, vB⟩ := RB
  obtain ⟨s, hs, hO⟩ := over_tip tA tB ha hρ hT vB
  set U := ball (0 : ℂ) s with hU
  set P := trans fA fB with hP
  have h0U : (0 : ℂ) ∈ U := mem_ball_self hs
  have h0U' : ((0 : ℝ) : ℂ) ∈ U := by rwa [Complex.ofReal_zero]
  have hPeq : ∀ z ∈ U, z ∈ Hbar → fB (P z) = fA z := fun z hz hz' => trans_eq tA.plate tB.plate hO hz hz'
  have hPH : ∀ z ∈ U, z ∈ Hbar → P z ∈ Hbar := fun z hz hz' => by
    by_contra hn
    have h1 : (P z).im < 0 := not_le.1 hn
    have h2 : z.im < 0 := (im_sign tA.plate tB.plate hO hz).2.2 h1
    exact absurd hz' (not_le.2 h2)
  have hP0 : P 0 = 0 := by
    have h1 := real_of (trans_real tA.plate tB.plate hO h0U')
    rw [Complex.ofReal_zero] at h1
    have h2 : fB ((P 0).re : ℂ) = a := by
      rw [← h1]; exact (hPeq 0 h0U (by have := real_mem 0; rwa [Complex.ofReal_zero] at this)).trans tA.tip
    show trans fA fB 0 = 0
    rw [h1, uB _ h2, Complex.ofReal_zero]
  have hdiff := trans_diff tA.plate tB.plate hO
  have hPd0 : 0 < deriv P 0 := by
    have := trans_deriv tA.plate tB.plate hO (x := 0) h0U'
    rwa [Complex.ofReal_zero] at this
  -- no turn
  obtain ⟨n, -, ⟨V, hV, hlim⟩, htr⟩ := trans_turn tA.plate tB.plate hO h0U'
  have hn : (n : ℝ) * (2 * π) = 0 := by
    have hRA : Reads k w₁ (coordField hWin fA θA (chi k) g) := by have := hC.reads _ mA; rwa [show (w₁, (c₁, h₁)).2.2 = h₁ from rfl, eA] at this
    have hRB : Reads k w₂ (coordField hWin fB θB (chi k) g) := by have := hC.reads _ mB; rwa [show (w₂, (c₂, h₂)).2.2 = h₂ from rfl, eB] at this
    obtain ⟨ε₁, hε₁, r₁⟩ := read_tip tA.plate hRA
    obtain ⟨ε₂, hε₂, r₂⟩ := read_tip tB.plate hRB
    have h3 : (trans fA fB ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, show trans fA fB 0 = 0 from hP0]; simp
    obtain ⟨ε₃, hε₃, r₃⟩ := htr _ _ _ (fun s => s.sign * lam k * (1 + w₂.cum s 0)) hε₂ (by rw [h3]; exact r₂)
    have h4 := N59_2Fin.read_unique hε₁ hε₃ r₁ r₃ .right
    have h5 := hcum .right
    have hχ : chi k ≠ 0 := (chi_pos' hk).ne'
    simp only [h5] at h4
    exact (mul_eq_zero.1 (by linarith : chi k * (n * (2 * π)) = 0)).resolve_left hχ
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto (fun z => θA z - θB (P z)) (𝓝[U ∩ H] (w : ℂ)) (𝓝 0) :=
    fun W _ hW0 => ⟨0, by rwa [Complex.ofReal_zero], by
      have := hlim 0 (mem_of_mem_nhds hV)
      rw [hn] at this
      exact this.mono_left (nhdsWithin_mono _ inter_subset_right)⟩
  -- parameters
  obtain ⟨φ, hφ⟩ := part_param hA ha₀.1 (ha₀.2.trans hq.1) hq.2
  obtain ⟨ψ, hψ⟩ := part_param hB hb₀.1 (hb₀.2.trans hp.1) hp.2
  have sc := arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2
  have sd := arc_simple hB hb₀.1 (hb₀.2.trans hp.1) hp.2
  obtain ⟨t₁, ht₁, et₁⟩ := hφ.surj ⟨ha₀.2.le, hq.1.le⟩
  obtain ⟨t₂, ht₂, et₂⟩ := hψ.surj ⟨hb₀.2.le, hp.1.le⟩
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have l₁ : 0 < t₁ := (hφ.mono.lt_iff_lt I0 ht₁).1 (by rw [hφ.zero, et₁]; exact ha₀.2)
  have l₃ : t₁ < 1 := (hφ.mono.lt_iff_lt ht₁ I1).1 (by rw [et₁, hφ.one]; exact hq.1)
  have r₁ : 0 < t₂ := (hψ.mono.lt_iff_lt I0 ht₂).1 (by rw [hψ.zero, et₂]; exact hb₀.2)
  have r₃ : t₂ < 1 := (hψ.mono.lt_iff_lt ht₂ I1).1 (by rw [et₂, hψ.one]; exact hp.1)
  have hntr : ∀ {X : Curve} {x y : ℝ}, X.Simple → 0 ≤ x → x < y → y ≤ 1 → ¬ (X.part x y).trace.Subsingleton := fun {X x y} hX h0 hxy h1 hs => by
    have h2 := arc_simple hX h0 hxy h1
    have h3 : (X.part x y).run 0 = (X.part x y).run 1 := hs (mem_image_of_mem _ I0) (mem_image_of_mem _ I1)
    exact zero_ne_one (h2 I0 I1 h3)
  have hn₁ : ¬ c₁.trace.Subsingleton := fun hs => hntr hA ht.1.le hq.1 hq.2 (by
    rw [← pA, (N7_3Fin.map_facts trA cA).2.2]; exact hs.image _)
  have hn₂ : ¬ c₂.trace.Subsingleton := fun hs => hntr hB hv.1.le hp.1 hp.2 (by
    rw [← pB, (N7_3Fin.map_facts trB cB).2.2]; exact hs.image _)
  have h00 : ∀ {X : Curve}, X.start = pt 0 → (X.part 0 0).trace ⊆ pt '' ({0} : Set ℂ) := fun {X} h1 => by
    rw [N47_3Fin.trace_part X le_rfl le_rfl zero_le_one]
    rintro _ ⟨s, hs, rfl⟩
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this]; exact ⟨0, rfl, h1.symm⟩
  have hst : ∀ {c X : Curve} {F : SphereMap} {x y : ℝ}, c.start = pt 0 → c.trace ⊆ closure half → ContinuousOn F (closure half) →
      c.map F = X.part x y → F (c.run 0) = X.run x := fun {c X F x y} _ h2 h3 h4 => by
    have h5 := (N7_3Fin.map_facts h2 h3).1
    rw [h4, N31_6.start_part] at h5
    exact h5.symm
  obtain ⟨v', w', g1, g2, g3, g4, g5⟩ := N62_4.stopped_buffered_extension (k := k) (K := {0}) (U := U) isCompact_singleton
    isPreconnected_singleton rfl (isConnected_compl_singleton_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0).isPreconnected (fun z hz => by rw [mem_singleton_iff.1 hz, map_zero]; rfl)
    hO.isOpen (singleton_subset_iff.2 h0U)
    (P := P) hdiff (trans_inj tA.plate tB.plate hO) hP0 hPd0 (fun z hz => trans_conj tA.plate tB.plate hO hz)
    (fun z hz => trans_mem hO hz.1 hz.2) (μ := fun z => θA z - θB (P z)) (trans_lift tA.plate tB.plate hO)
    (hC.ready _ mA) (hC.ready _ mB) (fun y _ hy => Complex.ofReal_injective ((mem_singleton_iff.1 hy).trans Complex.ofReal_zero.symm))
    (fun y _ hy => by
      rw [image_singleton, hP0] at hy
      exact Complex.ofReal_injective ((mem_singleton_iff.1 hy).trans Complex.ofReal_zero.symm))
    hG (h₁ := h₁) (h₂ := h₂) (by rw [eA, eB]; exact trans_field tA.plate tB.plate hO (chi k) g)
    (c := A.part a₀ q) (d := B.part b₀ p) sc sd sA sB trA trB hW (hC.test _ mA) (hC.test _ mB) hC.code
    (F := F₁) (G' := F₂) (K₁ := closure half) (K₂ := closure half) isClosed_closure.isCompact isClosed_closure.isCompact cA cB trA trB
    iA iB hn₁ hn₂
    (fun z hz => ⟨mem_shut hz.2, mem_shut (hPH z hz.1 hz.2), by
      rw [FA z hz.2, FB _ (hPH z hz.1 hz.2), hPeq z hz.1 hz.2]⟩)
    (s₁ := t₁) (s₂ := t₂) (p := t₁) (q := t₂) ⟨l₁, l₃⟩ ⟨r₁, r₃⟩ ⟨le_rfl, l₃⟩ ⟨le_rfl, r₃⟩
    (by rw [hφ.part hA sc ha₀.1 hq.2 le_rfl l₁ ht₁.2, hψ.part hB sd hb₀.1 hp.2 le_rfl r₁ ht₂.2, hφ.zero, hψ.zero, et₁, et₂]; exact h)
    (by rw [hφ.part hA sc ha₀.1 hq.2 l₁.le l₃ le_rfl, hφ.one, et₁]; exact pA)
    (by rw [hψ.part hB sd hb₀.1 hp.2 r₁.le r₃ le_rfl, hψ.one, et₂]; exact pB)
    (t := 0) (u := 0) ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩
    (by rw [← hφ.run t₁ ht₁, et₁]; exact hst sA trA cA pA)
    (by rw [← hψ.run t₂ ht₂, et₂]; exact hst sB trB cB pB)
    (h00 sA) (by rw [image_singleton, hP0]; exact h00 sB)
  have hv' : v' ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.trans g1.le, g2⟩
  have hw' : w' ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.trans g3.le, g4⟩
  rw [hφ.part hA sc ha₀.1 hq.2 le_rfl (ht₁.1.trans_lt g1) g2, hψ.part hB sd hb₀.1 hp.2 le_rfl (ht₂.1.trans_lt g3) g4, hφ.zero,
    hψ.zero] at g5
  refine ahead_of hA hB ha₀ hb₀ hrun (p := φ v') (q := ψ w') ?_ ?_ ?_ ?_ g5
  · rw [← et₁]; exact hφ.mono ht₁ hv' g1
  · exact (hφ.one ▸ hφ.mono.monotoneOn hv' I1 g2).trans hq.2
  · rw [← et₂]; exact hψ.mono ht₂ hw' g3
  · exact (hψ.one ▸ hψ.mono.monotoneOn hw' I1 g4).trans hp.2

end IGBlueprint.Lib.N47_3Fin
