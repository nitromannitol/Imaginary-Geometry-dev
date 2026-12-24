import IGBlueprint.Lib.N37_4FinBdc

/-!
# Node 37.4: a chart of a thin region along an open boundary arc

`Fam.image_open`: the image of the arc is open. `thin`: the region of the half plane below a graph over the arc. `Fam.exists_thin`:
if all charts take values in a set `Q` near the arc, there is one chart of the half plane with values in `Q` which behaves near an
increasing image of the arc like the given charts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H)

namespace IGBlueprint.Lib.N37_4Fin.Bd

theorem image_open {f : ℝ → ℝ} {A : Set ℝ} (hA : IsOpen A) (hm : StrictMonoOn f A) (hc : ContinuousOn f A) : IsOpen (f '' A) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← nhds_map hA hm hc hp]
  exact image_mem_map (hA.mem_nhds hp)

/-- The part of the half plane which is below the distance to `B`. -/
def thin (B : Set ℂ) : Set ℂ := {z | 0 < z.im ∧ z.im < infDist (z.re : ℂ) B}

theorem thin_open (B : Set ℂ) : IsOpen (thin B) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im
    ((continuous_infDist_pt B).comp (Complex.continuous_ofReal.comp Complex.continuous_re)))

theorem thin_off {B : Set ℂ} {z : ℂ} (hz : z ∈ thin B) : z ∉ B ∧ (z.re : ℂ) ∉ B := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := infDist_le_dist_of_mem (x := (z.re : ℂ)) h
    rw [dist_eq_norm] at h1
    have h2 : (z.re : ℂ) - z = ((-z.im : ℝ) : ℂ) * I := Complex.ext (by simp) (by simp)
    rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hz.1] at h1
    exact absurd hz.2 (not_lt.2 h1)
  · have h1 := hz.2
    rw [infDist_zero_of_mem h] at h1
    exact absurd hz.1 (not_lt.2 h1.le)

theorem thin_conn {B : Set ℂ} {J : Set ℝ} (hJ : IsPreconnected J) (hJB : ∀ x : ℝ, (x : ℂ) ∉ B → x ∈ J) (hpos : ∀ x ∈ J, 0 < infDist (x : ℂ) B) :
    IsPreconnected (thin B) := by
  have h1 : thin B = (fun p : ℝ × ℝ => (p.1 : ℂ) + ((p.2 * infDist (p.1 : ℂ) B : ℝ) : ℂ) * I) '' (J ×ˢ Ioo (0 : ℝ) 1) := by
    ext z
    constructor
    · intro hz
      have h2 := hJB _ (thin_off hz).2
      have h3 := hpos _ h2
      refine ⟨(z.re, z.im / infDist (z.re : ℂ) B), ⟨h2, div_pos hz.1 h3, (div_lt_one h3).2 hz.2⟩, ?_⟩
      show (z.re : ℂ) + ((z.im / infDist (z.re : ℂ) B * infDist (z.re : ℂ) B : ℝ) : ℂ) * I = z
      rw [div_mul_cancel₀ _ h3.ne']; exact Complex.re_add_im z
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      have h3 := hpos x hx
      have e1 : ((x : ℂ) + ((s * infDist (x : ℂ) B : ℝ) : ℂ) * I).re = x := by simp
      have e2 : ((x : ℂ) + ((s * infDist (x : ℂ) B : ℝ) : ℂ) * I).im = s * infDist (x : ℂ) B := by simp
      show 0 < _ ∧ _
      dsimp only
      rw [e1, e2]
      exact ⟨mul_pos hs.1 h3, by nlinarith [hs.2]⟩
  rw [h1]
  refine (hJ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  exact (Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp (continuous_snd.mul
    ((continuous_infDist_pt B).comp (Complex.continuous_ofReal.comp continuous_fst)))).mul continuous_const)

theorem ray_unbdd {T : Set ℂ} {a : ℂ} {v : ℝ} (hv : v ≠ 0) (h : ∀ t : ℝ, 0 ≤ t → a + ((t * v : ℝ) : ℂ) * I ∈ T) :
    ¬ Bornology.IsBounded (connectedComponentIn T a) := by
  intro hb
  have h1 : (fun t : ℝ => a + ((t * v : ℝ) : ℂ) * I) '' Ici 0 ⊆ connectedComponentIn T a := by
    refine (isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))).subset_connectedComponentIn ?_ ?_
    · exact ⟨0, self_mem_Ici, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩; exact h t ht
  obtain ⟨C, hC⟩ := (hb.subset h1).exists_norm_le
  have hv' := abs_pos.2 hv
  set t : ℝ := (|C| + ‖a‖ + 1) / |v| with ht
  have ht0 : 0 ≤ t := by positivity
  have h2 := hC _ ⟨t, ht0, rfl⟩
  have h3 : ‖((t * v : ℝ) : ℂ) * I‖ = |C| + ‖a‖ + 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0, ht, div_mul_cancel₀ _ hv'.ne']
  have h4 := norm_sub_norm_le (((t * v : ℝ) : ℂ) * I) (-a)
  rw [sub_neg_eq_add, norm_neg, h3, add_comm _ a] at h4
  have h5 : ‖a + ((t * v : ℝ) : ℂ) * I‖ ≤ C := h2
  linarith [le_abs_self C]

theorem thin_sq {B : Set ℂ} (hc : IsPreconnected (thin B)) : QuantumZipper.CA.RMT.HasHoloSqrt (thin B) := by
  refine QuantumZipper.CA.RMT.hasHoloSqrt_of_unbounded_compl (thin_open B) hc fun a ha => ?_
  by_cases h : a.im ≤ 0
  · refine ray_unbdd (v := -1) (by norm_num) fun t ht hm => ?_
    have := hm.1
    simp at this
    linarith
  · refine ray_unbdd (v := 1) one_ne_zero fun t ht hm => ha ⟨not_le.1 h, ?_⟩
    have := hm.2
    simp at this
    linarith

variable {S : Set ℂ} {P : Set ℝ} {ι : Type} {A : ι → Set ℝ} {c : ι → ℂ → ℂ} {Y : ι → ℝ → ℝ}

/-- **A chart of a thin region along the arc.** -/
theorem Fam.exists_thin (F : Fam S P A c Y) {Q : Set ℂ} (hQ : ∀ i, ∀ p ∈ A i, ∀ᶠ z in 𝓝[H] (Y i p : ℂ), c i z ∈ Q) :
    ∃ (φ : ℂ → ℂ) (g : ℝ → ℝ), DifferentiableOn ℂ φ H ∧ InjOn φ H ∧ MapsTo φ H Q ∧ StrictMonoOn g P ∧ ContinuousOn g P ∧ g 0 = 0 ∧
      ∀ i, ∀ p ∈ A i, Tendsto φ (𝓝[H] (g p : ℂ)) (map (c i) (𝓝[H] (Y i p : ℂ))) := by
  obtain ⟨φ₁, g₁, h1d, h1i, -, h1m, h1c, -, h1t⟩ := F.exists_map
  set Bad : Set ℂ := {z | z ∈ H ∧ φ₁ z ∉ Q} with hBad
  set B : Set ℂ := closure Bad ∪ (fun x : ℝ => (x : ℂ)) '' (g₁ '' P)ᶜ ∪ {-I} with hB
  have hBcl : IsClosed B := (isClosed_closure.union (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _
    (image_open F.Po h1m h1c).isClosed_compl)).union isClosed_singleton
  have hBne : B.Nonempty := ⟨-I, Or.inr rfl⟩
  have hoff : ∀ p ∈ P, ((g₁ p : ℝ) : ℂ) ∉ B := by
    rintro p hp ((h | ⟨x, hx, he⟩) | h)
    · obtain ⟨i, hi, -⟩ := F.dir p hp p hp
      have h2 : ∀ᶠ z in 𝓝[H] (g₁ p : ℂ), φ₁ z ∈ Q := (h1t i p hi).eventually (hQ i p hi)
      obtain ⟨O, hO, h3⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
      obtain ⟨z, hz, hzB⟩ := mem_closure_iff_nhds.1 h O hO
      exact hzB.2 (h3 ⟨hz, hzB.1⟩)
    · have he : (x : ℂ) = (g₁ p : ℂ) := he
      rw [Complex.ofReal_injective he] at hx
      exact hx (mem_image_of_mem _ hp)
    · have := congrArg Complex.im (show ((g₁ p : ℝ) : ℂ) = -I from h)
      simp at this
  have hpos : ∀ x ∈ g₁ '' P, 0 < infDist (x : ℂ) B := by
    rintro _ ⟨p, hp, rfl⟩; exact (hBcl.notMem_iff_infDist_pos hBne).1 (hoff p hp)
  have hconn : IsPreconnected (thin B) := thin_conn ((F.Pc.isPreconnected).image _ h1c) (fun x hx => by
    by_contra h; exact hx (Or.inl (Or.inr ⟨x, h, rfl⟩))) hpos
  have hin : ∀ p ∈ P, {z : ℂ | z.im < infDist (z.re : ℂ) B} ∈ 𝓝 (g₁ p : ℂ) := fun p hp => by
    refine (isOpen_lt Complex.continuous_im ((continuous_infDist_pt B).comp (Complex.continuous_ofReal.comp Complex.continuous_re))).mem_nhds ?_
    show ((g₁ p : ℝ) : ℂ).im < infDist (((g₁ p : ℝ) : ℂ).re : ℂ) B
    rw [Complex.ofReal_im, Complex.ofReal_re]; exact hpos _ (mem_image_of_mem _ hp)
  have F2 : Fam (thin B) P (fun _ : Unit => P) (fun _ => id) (fun _ => g₁) := {
    op := thin_open B
    pc := hconn
    ne := by
      have h3 := hpos _ (mem_image_of_mem g₁ F.P0)
      refine ⟨(g₁ 0 : ℂ) + ((infDist (g₁ 0 : ℂ) B / 2 : ℝ) : ℂ) * I, ?_⟩
      have e1 : ((g₁ 0 : ℂ) + ((infDist (g₁ 0 : ℂ) B / 2 : ℝ) : ℂ) * I).re = g₁ 0 := by simp
      have e2 : ((g₁ 0 : ℂ) + ((infDist (g₁ 0 : ℂ) B / 2 : ℝ) : ℂ) * I).im = infDist (g₁ 0 : ℂ) B / 2 := by simp
      show 0 < _ ∧ _
      rw [e1, e2]; exact ⟨half_pos h3, half_lt_self h3⟩
    univ := fun h => (thin_off (h ▸ mem_univ (-I) : -I ∈ thin B)).1 (Or.inr rfl)
    sq := thin_sq hconn
    Po := F.Po
    Pc := F.Pc
    P0 := F.P0
    Ao := fun _ => F.Po
    AP := fun _ => Subset.rfl
    dir := fun p hp q hq => ⟨(), hp, hq⟩
    Ym := fun _ => h1m
    Yc := fun _ => h1c
    reg := fun _ p hp => by
      obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 (hin p hp)
      exact ⟨r, hr, differentiableOn_id, fun z hz => ⟨hz.1, h3 hz.2⟩⟩
    inj := fun _ p _ q _ => ⟨1, one_pos, fun _ _ _ _ h => h⟩
    out := fun _ p hp K hK hKc => by
      refine mem_nhdsWithin_of_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds fun h => ?_)
      have h3 := (hK h).1
      rw [Complex.ofReal_im] at h3; exact lt_irrefl _ h3
    con := fun _ _ p _ _ => ⟨_, id, id, neBot_H _, tendsto_id, tendsto_id, Eventually.of_forall fun _ => rfl⟩ }
  obtain ⟨φ₂, g₂, h2d, h2i, h2S, h2m, h2c, h20, h2t⟩ := F2.exists_map
  have hNH : thin B ⊆ H := fun z hz => hz.1
  refine ⟨φ₁ ∘ φ₂, g₂, h1d.comp h2d fun z hz => hNH (h2S hz), h1i.comp h2i fun z hz => hNH (h2S hz), fun z hz => ?_, h2m, h2c, h20,
    fun i p hp => (h1t i p hp).comp ?_⟩
  · by_contra h
    exact (thin_off (h2S hz)).1 (Or.inl (Or.inl (subset_closure ⟨hNH (h2S hz), h⟩)))
  · have := h2t () p (F.AP i hp)
    rwa [Filter.map_id] at this

end IGBlueprint.Lib.N37_4Fin.Bd
