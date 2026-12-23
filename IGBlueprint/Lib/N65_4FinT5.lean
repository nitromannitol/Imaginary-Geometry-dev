import IGBlueprint.Lib.N65_4FinT1
import IGBlueprint.Lib.N59_1FinFlw

/-!
# Node 65.4: two flow lines at a real point, in two fields

`twin_go`: `N59_1Fin.common_go` for two fields which agree near the point. `twin_flow`: the flow step of 59.1 for two fields. The proofs are those of 59.1; the comparison
of the two charts uses `twin_field` and `twin_open`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real ComplexOrder

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest diskCodeValid ChartCodeGood openingWord)
open IGBlueprint.Lib.N62_4ChartLaw (gauss primCode logCode)
open QuantumZipper (Hbar)

variable {A B : Curve} {a₀ b₀ t v u e : ℝ}
variable {k : ℝ} {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {b : Steps} {gA gB : HField} {r r' x y ρ p q : ℝ} {S S' : Curve} {σ : Side}

/-- `N59_1Fin.common_go` for two fields which agree near `y`. -/
theorem twin_go {O : Set ℂ} (hOo : IsOpen O) (hsame : Same O gA gB) (hρO : ball (y : ℂ) ρ ⊆ O) (hk : 0 < k) (hC : Loaded k C G Q E) (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ico (0 : ℝ) t) (hb₀ : b₀ ∈ Ico (0 : ℝ) v) (h : A.part a₀ t = B.part b₀ v) (hy : A.run t = realPt y)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a₀) ∧ pt z ∉ S'.trace ∧ pt z ∉ B.run '' Icc 0 b₀)
    (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r) ∧ 0 < σ.sign * (w - r'))
    (hch : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → w ∈ b.changes → w = y) (hu : u ∈ Ioc a₀ t) (he : e ∈ Ioc (0 : ℝ) v)
    (hue : A.part u t = B.part e v) (hin : ∀ s ∈ Icc u t, ∃ z ∈ ball (y : ℂ) ρ, A.run s = pt z)
    (hcase : (u = t ∧ e = v) ∨ y ∉ b.changes) (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1) (RA : Restart C k b gA r S A σ u x q)
    (RB : Restart C k b gB r' S' B σ e x p) : Ahead A B t v := by
  obtain ⟨hbe, hpre⟩ := same_before hA hB ha₀ ht.2.le hb₀ hv.2.le h hu he hue
  have hu0 : 0 ≤ u := ha₀.1.trans hu.1.le
  have hrun : A.run t = B.run v := (arc_run h).2
  have himg : A.run '' Icc u t = B.run '' Icc e v := arc_image hu0 hu.2 ht.2.le he.1.le he.2 hv.2.le hue
  have hin' : ∀ s ∈ Icc e v, ∃ z ∈ ball (y : ℂ) ρ, B.run s = pt z := fun s hs => by
    obtain ⟨s', hs', h1⟩ : B.run s ∈ A.run '' Icc u t := himg ▸ mem_image_of_mem _ hs
    obtain ⟨z, hz, h2⟩ := hin s' hs'
    exact ⟨z, hz, h1 ▸ h2⟩
  obtain ⟨fA, θA, w₁, c₁, h₁, F₁, tA, mA, eA, sA, trA, FA, cA, iA, pA, kA⟩ := RA
  obtain ⟨fB, θB, w₂, c₂, h₂, F₂, tB, mB, eB, sB, trB, FB, cB, iB, pB, kB⟩ := RB
  obtain ⟨φ₁, τ₁, S₁, N₁, P₁, hτ₁, hφ₁, hx₁, L₁⟩ := leg hA hu0 hu.2 hq.1 hq.2 hin tA sA trA FA cA iA pA
  obtain ⟨φ₂, τ₂, S₂, N₂, P₂, hτ₂, hφ₂, hx₂, L₂⟩ := leg hB he.1.le he.2 hp.1 hp.2 hin' tB sB trB FB cB iB pB
  have hx : (x : ℂ) ∈ ball (y : ℂ) ρ := by
    obtain ⟨z, hz, h1⟩ := hin u ⟨le_rfl, hu.2⟩
    rwa [show (x : ℂ) = z from OnePoint.coe_injective (hx₁.symm.trans h1)]
  -- the closed sets agree close to `y`
  have hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ seen S A u ↔ z ∈ seen S' B e := by
    intro z hz
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hfar z hz
    rw [seen_iff hu0 (hu.2.trans ht.2.le), seen_iff he.1.le (he.2.trans hv.2.le)]
    have h1 := arc_image ha₀.1 hu.1.le (hu.2.trans ht.2.le) hb₀.1 hbe.le (he.2.trans hv.2.le) hpre
    rw [← Icc_union_Icc_eq_Icc ha₀.1 hu.1.le, ← Icc_union_Icc_eq_Icc hb₀.1 hbe.le, image_union, image_union, h1]
    constructor
    · rintro (h2 | h2 | h2)
      · exact absurd h2 n1
      · exact absurd h2 n2
      · exact Or.inr (Or.inr h2)
    · rintro (h2 | h2 | h2)
      · exact absurd h2 n3
      · exact absurd h2 n4
      · exact Or.inr (Or.inr h2)
  have hrB : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r') := fun w hw => (hside w hw).2
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := leg_fill hA hu0 hq.2 tA sA P₁ hτ₁ L₁ (fun z hz => (hfar z hz).1.1)
    fun w hw => (hside w hw).1
  set U := zone fA y ρ with hU
  have hO : Over fA fB U := over_zone tA tB hx hT
  have hUO : ∀ z ∈ U, z ∈ H → fA z ∈ O := fun z hz hz' => hρO (zone_up hz (H_sub hz'))
  set P := trans fA fB with hP
  have hP0 : P 0 = 0 := trans_zero tA tB hx hT hrB
  have h0U : (0 : ℂ) ∈ U := k7 k3
  have hray : ∀ w ∈ σ.ray, (w : ℂ) ∈ U → P w = ((P w).re : ℂ) ∧ (P w).re ∈ σ.ray := fun w hw hwU => trans_ray tA tB hx hT hrB hw hwU
  have hPeq : ∀ z ∈ U, z ∈ Hbar → fB (P z) = fA z := fun z hz hz' => trans_eq tA.plate tB.plate hO hz hz'
  have hPH : ∀ z ∈ U, z ∈ Hbar → P z ∈ Hbar := fun z hz hz' => by
    by_contra hn
    have h1 : (P z).im < 0 := not_le.1 hn
    have h2 : z.im < 0 := (im_sign tA.plate tB.plate hO hz).2.2 h1
    exact absurd hz' (not_le.2 h2)
  -- the marks
  have mark : ∀ w ∈ σ.ray, (w : ℂ) ∈ U → (fA w).re ∉ b.changes := by
    intro w hw hwU hmem
    have h1 := tA.im_ray hw
    have h2 := zone_up hwU (real_mem w)
    have h3 := tA.free w hw
    rw [real_of h1] at h2 h3
    rcases hcase with ⟨h4, -⟩ | h4
    · have h5 : (x : ℂ) = y := OnePoint.coe_injective (hx₁.symm.trans ((congrArg A.run h4).trans hy))
      rw [hch _ h2 hmem, ← h5] at h3
      exact h3 tA.mem
    · exact h4 (hch _ h2 hmem ▸ hmem)
  have hm₁ : ∀ m ∈ w₁.marks, (m : ℂ) ∈ K → m = 0 := by
    intro m hm hmK
    refine (k8 m hmK).resolve_right fun h1 => ?_
    have h2 : m ≠ 0 := fun h3 => by rw [h3] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
    exact mark m h1 (k7 hmK) (kA m hm h2 (tA.free m h1))
  have hm₂ : ∀ m ∈ w₂.marks, (m : ℂ) ∈ P '' K → m = 0 := by
    rintro m hm ⟨z, hz, h1⟩
    have h2 : z.im = 0 := by
      obtain ⟨i1, i2⟩ := im_sign tA.plate tB.plate hO (k7 hz)
      have h3 : (P z).im = 0 := by rw [h1, Complex.ofReal_im]
      rcases lt_trichotomy z.im 0 with h4 | h4 | h4
      · exact absurd (i2.1 h4) (by rw [show trans fA fB z = P z from rfl, h3]; exact lt_irrefl _)
      · exact h4
      · exact absurd (i1.1 h4) (by rw [show trans fA fB z = P z from rfl, h3]; exact lt_irrefl _)
    have h3 := real_of h2
    rw [h3] at hz h1
    rcases k8 _ hz with h4 | h4
    · rw [h4, Complex.ofReal_zero, hP0] at h1
      exact Complex.ofReal_injective (h1.symm.trans Complex.ofReal_zero.symm)
    · exfalso
      have h5 : m ∈ σ.ray := by have := (hray _ h4 (k7 hz)).2; rwa [h1, Complex.ofReal_re] at this
      have h6 : m ≠ 0 := fun h7 => by rw [h7] at h5; exact absurd (show (0 : ℝ) < σ.sign * 0 from h5) (by simp)
      have h7 := kB m hm h6 (tB.free m h5)
      rw [← h1, hPeq _ (k7 hz) (real_mem _)] at h7
      exact mark _ h4 (k7 hz) h7
  -- free points close to the tip, where the arguments are zero
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto (fun z => θA z - θB (P z)) (𝓝[H] (w : ℂ)) (𝓝 0) := by
    intro V hV h0V
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hV.inter hO.isOpen) 0 ⟨h0V, h0U⟩
    have hs0 : 0 < δ / 2 := by positivity
    obtain ⟨hwV, hwU⟩ := hb (show ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ ball 0 δ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    have hwr := ray_of σ hs0
    set w : ℝ := σ.sign * (δ / 2) with hw
    refine ⟨w, hwV, ?_⟩
    have nz : ∀ {w : ℝ}, w ∈ σ.ray → w ≠ 0 := fun {w} h1 h2 => by
      rw [h2] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
    have h1 := tA.flat w (nz hwr) (tA.free w hwr)
    obtain ⟨h2, h3⟩ := hray w hwr hwU
    have h4 := tB.flat _ (nz h3) (tB.free _ h3)
    rw [← h2] at h4
    have h5 : Tendsto P (𝓝[H] (w : ℂ)) (𝓝[H] (P w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (((trans_diff tA.plate tB.plate hO).differentiableAt (hO.isOpen.mem_nhds hwU)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.isOpen.mem_nhds hwU)] with z hz hz'
        exact trans_mem hO hz' hz
    have := h1.sub (h4.comp h5)
    rwa [sub_zero] at this
  -- the comparison
  have hdiff := trans_diff tA.plate tB.plate hO
  have hpt : ∀ s ∈ Icc 0 τ₂, ∀ z, c₂.run s = pt z → z ∈ P '' K := by
    intro s hs z hz
    obtain ⟨g1, z', hz', g2, g3, g4⟩ := L₂ s hs
    have g5 : z' = z := OnePoint.coe_injective (g2.symm.trans hz)
    rw [g5] at hz' g3 g4
    obtain ⟨s', hs', g6⟩ : B.run (φ₂ s) ∈ A.run '' Icc u t := himg ▸ mem_image_of_mem _ g1
    have g7 := P₁.maps (le_refl 0) hτ₁.1 hτ₁.2.le
    rw [P₁.zero, hφ₁] at g7
    obtain ⟨s₁, hs₁, g8⟩ : s' ∈ φ₁ '' Icc 0 τ₁ := g7 ▸ hs'
    obtain ⟨-, z₁, hz₁, n1, n2, n3⟩ := L₁ s₁ hs₁
    have hz₁K : z₁ ∈ K := k6 s₁ hs₁ z₁ n1
    have n4 : fB z = fA z₁ := OnePoint.coe_injective (by
      show pt (fB z) = pt (fA z₁)
      rw [g4, n3, g8, g6])
    have n5 := hPeq z₁ (k7 hz₁K) hz₁
    refine ⟨z₁, hz₁K, ?_⟩
    by_cases n6 : fB z ∈ seen S' B e
    · -- the tip
      have m1 : φ₂ s ≤ 1 := g1.2.trans hv.2.le
      have m2 : φ₂ s = e := not_seen hB he.1.le g1.1 m1 g4 (hfar _ g3).2.1 n6
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ₂.2.le⟩
      have m3 : s = 0 := P₂.mono.injOn hs01 ⟨le_rfl, zero_le_one⟩ (m2.trans P₂.zero.symm)
      have m4 : z = 0 := by
        rw [m3] at hz
        exact (OnePoint.coe_injective ((show pt 0 = c₂.run 0 from sB.symm).trans hz)).symm
      have m5 : A.run s' = A.run u := by rw [g6, m2]; exact (arc_run hue).1.symm
      have m6 : s' = u := hA ⟨hu0.trans hs'.1, hs'.2.trans ht.2.le⟩ ⟨hu0, hu.2.trans ht.2.le⟩ m5
      have m7 : s₁ = 0 := P₁.mono.injOn ⟨hs₁.1, hs₁.2.trans hτ₁.2.le⟩ ⟨le_rfl, zero_le_one⟩ ((g8.trans m6).trans P₁.zero.symm)
      have m8 : z₁ = 0 := by
        rw [m7] at n1
        exact (OnePoint.coe_injective ((show pt 0 = c₁.run 0 from sA.symm).trans n1)).symm
      rw [m8, m4, hP0]
    · exact (tB.single hz' (hPH _ (k7 hz₁K) hz₁) (n4.trans n5.symm) n6).symm
  obtain ⟨φ, hφ⟩ := part_param hA ha₀.1 (ha₀.2.trans hq.1) hq.2
  obtain ⟨ψ, hψ⟩ := part_param hB hb₀.1 (hb₀.2.trans hp.1) hp.2
  have sc := arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2
  have sd := arc_simple hB hb₀.1 (hb₀.2.trans hp.1) hp.2
  obtain ⟨s₁, hs₁, es₁⟩ := hφ.surj ⟨hu.1.le, hu.2.trans hq.1.le⟩
  obtain ⟨t₁, ht₁, et₁⟩ := hφ.surj ⟨ha₀.2.le, hq.1.le⟩
  obtain ⟨s₂, hs₂, es₂⟩ := hψ.surj ⟨hbe.le, he.2.trans hp.1.le⟩
  obtain ⟨t₂, ht₂, et₂⟩ := hψ.surj ⟨hb₀.2.le, hp.1.le⟩
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have l₁ : 0 < s₁ := (hφ.mono.lt_iff_lt I0 hs₁).1 (by rw [hφ.zero, es₁]; exact hu.1)
  have l₂ : s₁ ≤ t₁ := (hφ.mono.le_iff_le hs₁ ht₁).1 (by rw [es₁, et₁]; exact hu.2)
  have l₃ : t₁ < 1 := (hφ.mono.lt_iff_lt ht₁ I1).1 (by rw [et₁, hφ.one]; exact hq.1)
  have r₁ : 0 < s₂ := (hψ.mono.lt_iff_lt I0 hs₂).1 (by rw [hψ.zero, es₂]; exact hbe)
  have r₂ : s₂ ≤ t₂ := (hψ.mono.le_iff_le hs₂ ht₂).1 (by rw [es₂, et₂]; exact he.2)
  have r₃ : t₂ < 1 := (hψ.mono.lt_iff_lt ht₂ I1).1 (by rw [et₂, hψ.one]; exact hp.1)
  have hPd0 : 0 < deriv P 0 := by
    have := trans_deriv tA.plate tB.plate hO (x := 0) (by rwa [Complex.ofReal_zero])
    rwa [Complex.ofReal_zero] at this
  have hsub : U ∩ H ⊆ H := inter_subset_right
  have hW : openingWord w₁ = openingWord w₂ := twin_open tA.plate tB.plate hO h0U hP0 hG hOo hsame hUO hk
    (by have := hC.reads _ mA; rwa [show (w₁, (c₁, h₁)).2.2 = h₁ from rfl, eA] at this)
    (by have := hC.reads _ mB; rwa [show (w₂, (c₂, h₂)).2.2 = h₂ from rfl, eB] at this)
  have hret₁ : (c₁.part 0 τ₁).trace ⊆ pt '' K := by
    rw [N47_3Fin.trace_part c₁ le_rfl hτ₁.1 hτ₁.2.le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, z, -, h1, -⟩ := L₁ s hs
    exact ⟨z, k6 s hs z h1, h1.symm⟩
  have hret₂ : (c₂.part 0 τ₂).trace ⊆ pt '' (P '' K) := by
    rw [N47_3Fin.trace_part c₂ le_rfl hτ₂.1 hτ₂.2.le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, z, -, h1, -⟩ := L₂ s hs
    exact ⟨z, hpt s hs z h1, h1.symm⟩
  obtain ⟨v', w', g1, g2, g3, g4, g5⟩ := N62_4.stopped_buffered_extension (k := k) (K := K) (U := U) k1 k2 k3 k4 k5 hO.isOpen k7
    (P := P) hdiff (trans_inj tA.plate tB.plate hO) hP0 hPd0 (fun z hz => trans_conj tA.plate tB.plate hO hz)
    (fun z hz => trans_mem hO hz.1 hz.2) (μ := fun z => θA z - θB (P z)) (trans_lift tA.plate tB.plate hO)
    (hC.ready _ mA) (hC.ready _ mB) hm₁ hm₂
    (fun V hV h0V => by
      obtain ⟨w, hw, h1⟩ := hG V hV h0V
      exact ⟨w, hw, h1.mono_left (nhdsWithin_mono _ hsub)⟩)
    (h₁ := h₁) (h₂ := h₂) (by rw [eA, eB]; exact twin_field tA.plate tB.plate hO hOo hsame hUO (chi k))
    (c := A.part a₀ q) (d := B.part b₀ p) sc sd sA sB trA trB hW (hC.test _ mA) (hC.test _ mB) hC.code
    (F := F₁) (G' := F₂) (K₁ := closure half) (K₂ := closure half) isClosed_closure.isCompact isClosed_closure.isCompact cA cB trA trB
    iA iB N₁ N₂
    (fun z hz => ⟨mem_shut hz.2, mem_shut (hPH z hz.1 hz.2), by
      rw [FA z hz.2, FB _ (hPH z hz.1 hz.2), hPeq z hz.1 hz.2]⟩)
    (s₁ := s₁) (s₂ := s₂) (p := t₁) (q := t₂) ⟨l₁, l₂.trans_lt l₃⟩ ⟨r₁, r₂.trans_lt r₃⟩ ⟨l₂, l₃⟩ ⟨r₂, r₃⟩
    (by rw [hφ.part hA sc ha₀.1 hq.2 le_rfl l₁ hs₁.2, hψ.part hB sd hb₀.1 hp.2 le_rfl r₁ hs₂.2, hφ.zero, hψ.zero, es₁, es₂]; exact hpre)
    (by rw [hφ.part hA sc ha₀.1 hq.2 l₁.le (l₂.trans_lt l₃) le_rfl, hφ.one, es₁]; exact pA)
    (by rw [hψ.part hB sd hb₀.1 hp.2 r₁.le (r₂.trans_lt r₃) le_rfl, hψ.one, es₂]; exact pB)
    (t := τ₁) (u := τ₂) hτ₁ hτ₂
    (by rw [← hφ.run t₁ ht₁, et₁, ← hφ₁]; exact (P₁.run τ₁ ⟨hτ₁.1, hτ₁.2.le⟩).symm)
    (by rw [← hψ.run t₂ ht₂, et₂, ← hφ₂]; exact (P₂.run τ₂ ⟨hτ₂.1, hτ₂.2.le⟩).symm) hret₁ hret₂
  have hv' : v' ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.trans g1.le, g2⟩
  have hw' : w' ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.trans g3.le, g4⟩
  rw [hφ.part hA sc ha₀.1 hq.2 le_rfl (ht₁.1.trans_lt g1) g2, hψ.part hB sd hb₀.1 hp.2 le_rfl (ht₂.1.trans_lt g3) g4, hφ.zero,
    hψ.zero] at g5
  refine ahead_of hA hB ha₀ hb₀ hrun (p := φ v') (q := ψ w') ?_ ?_ ?_ ?_ g5
  · rw [← et₁]; exact hφ.mono ht₁ hv' g1
  · exact (hφ.one ▸ hφ.mono.monotoneOn hv' I1 g2).trans hq.2
  · rw [← et₂]; exact hψ.mono ht₂ hw' g3
  · exact (hψ.one ▸ hψ.mono.monotoneOn hw' I1 g4).trans hp.2

/-- **Two flow lines in fields which agree near `y`** go on together after a common arrival at `y`. -/
theorem twin_flow (hk : 0 < k) (hL : Loaded k C G Q E) {O : Set ℂ} (hOo : IsOpen O) (hsame : Same O gA gB) (hyO : (y : ℂ) ∈ O) (hA : A.Simple) (hB : B.Simple)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hS : A.run t ∉ S.trace) (hS' : B.run v ∉ S'.trace) (hm : Meet A B t v) (hy : A.run t = realPt y)
    (hr : 0 < σ.sign * (y - r)) (hr' : 0 < σ.sign * (y - r')) (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1)
    (h : ∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ b.changes) ∧
      Restart C k b gA r S A σ u x q ∧ Restart C k b gB r' S' B σ e x p) : Ahead A B t v := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hm⟩ := hm
  have hy' : B.run v = realPt y := (arc_run hm).2 ▸ hy
  have hcl : ∀ (X : Curve) (w : ℝ), IsClosed (X.run '' Icc 0 w) := fun X w =>
    (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have n1 : realPt y ∉ A.run '' Icc 0 a₀ := by
    rintro ⟨s, hs, h1⟩
    have := hA ⟨hs.1, hs.2.trans (ha₀.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ (h1.trans hy.symm)
    linarith [hs.2, ha₀.2]
  have n2 : realPt y ∉ B.run '' Icc 0 b₀ := by
    rintro ⟨s, hs, h1⟩
    have := hB ⟨hs.1, hs.2.trans (hb₀.2.le.trans hv.2.le)⟩ ⟨hv.1.le, hv.2.le⟩ (h1.trans hy'.symm)
    linarith [hs.2, hb₀.2]
  have e1 := far_of (N4_1.isCompact_trace S).isClosed (hy ▸ hS)
  have e2 := far_of (N4_1.isCompact_trace S').isClosed (hy' ▸ hS')
  have e3 := far_of (hcl A a₀) n1
  have e4 := far_of (hcl B b₀) n2
  have e5 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), 0 < σ.sign * (z.re - r) ∧ 0 < σ.sign * (z.re - r') := by
    have c1 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r)) (y : ℂ) := by fun_prop
    have c2 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r')) (y : ℂ) := by fun_prop
    exact (c1.eventually (lt_mem_nhds hr)).and (c2.eventually (lt_mem_nhds hr'))
  have e6 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), z.re ∈ b.changes → z.re = y := by
    have h1 : ((b.changes : Set ℝ) \ {y})ᶜ ∈ 𝓝 y :=
      ((b.changes.finite_toSet.subset diff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
    have c1 : ContinuousAt (fun z : ℂ => z.re) (y : ℂ) := by fun_prop
    filter_upwards [c1.eventually h1] with z hz hz'
    by_contra hn
    exact hz ⟨hz', hn⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (hOo.mem_nhds hyO)))))))
  -- times close to `t`
  have e7 : ∀ᶠ s in 𝓝 t, A.run s ∈ (fun z => pt z) '' ball (y : ℂ) ρ := by
    refine (N17_2Window.continuous_run A).continuousAt.eventually ?_
    rw [hy]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hρ))
  obtain ⟨δ, hδ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 e7
  obtain ⟨u, hu, e, he, x, hue, hcase, RA, RB⟩ := h (max a₀ (t - δ)) (max_lt ha₀.2 (by linarith))
  refine twin_go hOo hsame (fun z hz => (hb z hz).2.2.2.2.2.2) hk hL hA hB ht hv ha₀ hb₀ hm hy (ρ := ρ) (fun z hz => ?_) (fun w hw => ?_) (fun w hw => ?_)
    ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩ he hue (fun s hs => ?_) hcase hq hp RA RB
  · obtain ⟨h1, h2, h3, h4, -⟩ := hb z hz
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · obtain ⟨-, -, -, -, h5, -⟩ := hb w hw
    exact h5
  · obtain ⟨-, -, -, -, -, h6, -⟩ := hb w hw
    exact h6
  · obtain ⟨z, hz, h1⟩ := hb' s (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := (le_max_right a₀ (t - δ)).trans_lt hu.1
      constructor <;> linarith [hs.1, hs.2])
    exact ⟨z, hz, h1.symm⟩

end IGBlueprint.Lib.N65_4Fin
