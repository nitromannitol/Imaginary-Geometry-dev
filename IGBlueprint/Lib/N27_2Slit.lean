import IGBlueprint.Lib.N74_1Circle
import IGBlueprint.Lib.SectorSeparation

/-! A simple slit has an increasing bank. The opposite circle arc covers the whole slit,
so a repeated value on the first arc would give interlaced accesses. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N27_2
open N74_1Full SectorSeparation

theorem planar_chart {q : ℝ → ℂ} (h : ContinuousOn q (Icc 0 1))
    (i : InjOn q (Icc 0 1)) :
    ∃ f, Extended f disc (pt '' (q '' Icc 0 1))ᶜ ∧ closure (pt '' (q '' Icc 0 1))ᶜ = univ := by
  let K := q '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn h
  have hconn : IsConnected (pt '' Kᶜ) :=
    (InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one h i).image
      _ OnePoint.continuous_coe.continuousOn
  have ho : IsConnected (pt '' K)ᶜ := by
    refine hconn.subset_closure ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
      exact hz (OnePoint.coe_injective he ▸ hw)
    · intro y hy
      induction y using OnePoint.rec with
      | infty => exact pole_mem_closure hK
      | coe z => exact subset_closure ⟨z,fun hz => hy ⟨z,hz,rfl⟩,rfl⟩
  have hd : interior (pt '' K) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨z,hz,rfl⟩ := interior_subset hy
    have hs : pt ⁻¹' interior (pt '' K) ⊆ K := by
      intro w hw
      obtain ⟨v,hv,he⟩ := interior_subset (show pt w ∈ interior (pt '' K) from hw)
      exact OnePoint.coe_injective he ▸ hv
    have hz' : z ∈ interior K :=
      interior_maximal hs (isOpen_interior.preimage OnePoint.continuous_coe) hy
    rw [QuantumZipper.CA.Topo.interior_arc_eq_empty ⟨q,h,i,rfl⟩] at hz'
    exact hz'
  let e : unitInterval → Sph := fun s => pt (q s)
  have ce : Continuous e := OnePoint.continuous_coe.comp (h.comp_continuous
    continuous_subtype_val (fun s : unitInterval => s.2))
  have ie : Function.Injective e :=
    fun s t he => Subtype.ext (i s.2 t.2 (OnePoint.coe_injective he))
  have hr : pt '' K = range e := by rw [show K = q '' Icc 0 1 from rfl, image_image, image_eq_range]
  have hl : LocallyConnectedSpace (pt '' K) := by
    rw [hr]
    have := locallyConnectedSpace_unitInterval
    exact (ce.isClosedEmbedding ie).isEmbedding.toHomeomorph.symm.locallyConnectedSpace
  have hn : (pt '' K).Nontrivial := by
    rw [hr]
    exact ⟨_,mem_range_self 0,_,mem_range_self 1,ie.ne zero_ne_one⟩
  obtain ⟨z,hz⟩ := ho.nonempty
  obtain ⟨f,hf⟩ := SphereRiemann.exists_extended (hK.image OnePoint.continuous_coe)
    (by change IsConnected (pt '' K); rw [hr]; exact isConnected_range ce) hn hl
    ⟨z,hz,(ho.isPreconnected.connectedComponentIn hz).symm⟩
  exact ⟨f,hf,by rw [closure_compl,hd,compl_empty]⟩

theorem simple_slit {p : ℝ → ℂ} {d : ℝ} (hd : 0 < d)
    (hc : ContinuousOn p (Icc (-d) d)) (hi : InjOn p (Icc (-d) d)) :
    ∃ f, Extended f disc ((pt ∘ p) '' Icc (-d) d)ᶜ ∧
      closure ((pt ∘ p) '' Icc (-d) d)ᶜ = univ := by
  let u : ℝ → ℝ := fun r => (2*r-1)*d
  have cu : Continuous u := by unfold u; fun_prop
  have hu : MapsTo u (Icc 0 1) (Icc (-d) d) := by
    intro r hr
    unfold u; constructor <;> nlinarith [hr.1,hr.2]
  have iu : InjOn u (Icc 0 1) := by
    intro i _ j _ he
    unfold u at he
    linarith [mul_right_cancel₀ hd.ne' he]
  have he : u '' Icc 0 1 = Icc (-d) d := by
    refine hu.image_subset.antisymm ?_
    intro x hx
    refine ⟨(x+d)/(2*d),⟨div_nonneg (by linarith [hx.1]) (by positivity),?_⟩,?_⟩
    · rw [div_le_iff₀ (by positivity : 0 < 2*d)]
      linarith [hx.2]
    · unfold u
      field_simp
      ring
  have hh := planar_chart (hc.comp cu.continuousOn hu) (hi.comp iu hu)
  simpa only [image_comp, he] using hh

theorem increasing_bank {U : Region} {f : SphereMap} (hf : Extended f disc U)
    {d α β : ℝ} (hd : 0 < d) (hab : α < β) (hba : β < α + 2*π)
    {p : ℝ → ℂ} {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ t, g t ∈ Icc (-d) d)
    (hp : ∀ t, f (cpt t) = pt (p (g t))) (ha : g α = -d) (hb : g β = d)
    (ha' : g (α + 2*π) = -d) :
    StrictMonoOn g (Icc α β) := by
  have hh {x y : ℝ} (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (hxy : x < y)
      (he : g x = g y) : False := by
    have hn := ArcNonconstancy.not_const_on_arc hf hxy (f (cpt x))
    push Not at hn
    obtain ⟨z,hz,hn⟩ := hn
    obtain ⟨w,hw,hwz⟩ := intermediate_value_Icc' hba.le hc.continuousOn
      (show g z ∈ Icc (g (α+2*π)) (g β) by rw [ha',hb]; exact hg z)
    have hew : f (cpt w) = f (cpt z) := by rw [hp w,hp z,hwz]
    have hey : f (cpt y) = f (cpt x) := by rw [hp x,hp y,he]
    have hyw : y < w := (hy.2.trans hw.1).lt_of_ne fun h =>
      hn (hew.symm.trans (h ▸ hey))
    have hwx : w < x + 2*π := by
      by_contra! h
      have h1 : w = α + 2*π := by linarith [hx.1,hw.2]
      have h2 : x = α := by linarith [hx.1,hw.2]
      apply hn
      rw [hp z,hp x,← hwz,h1,h2,ha,ha']
    exact not_interlaced hf _ _ hn.symm
      ⟨x,z,y,w,hz.1,hz.2,hyw,hwx,⟨cpt_mem_unitCircle _,rfl⟩,⟨cpt_mem_unitCircle _,hey⟩,
        ⟨cpt_mem_unitCircle _,rfl⟩,⟨cpt_mem_unitCircle _,hew⟩⟩
  refine ContinuousOn.strictMonoOn_of_injOn_Icc hab.le (by rw [ha,hb]; linarith) hc.continuousOn ?_
  intro x hx y hy he
  exact le_antisymm (not_lt.mp fun h => hh hy hx h he.symm) (not_lt.mp fun h => hh hx hy h he)

theorem slit_chart {p : ℝ → ℂ} {d : ℝ} (hd : 0 < d)
    (hc : ContinuousOn p (Icc (-d) d)) (hi : InjOn p (Icc (-d) d)) :
    ∃ (f : SphereMap) (g : ℝ → ℝ) (c : ℝ),
      Extended f disc ((pt ∘ p) '' Icc (-d) d)ᶜ ∧ Continuous g ∧
      (∀ t, g t ∈ Icc (-d) d) ∧ (∀ t, f (cpt t) = pt (p (g t))) ∧
      g c = 0 ∧ ∃ J ∈ 𝓝 c, StrictMonoOn g J := by
  obtain ⟨f,hf,hdense⟩ := simple_slit hd hc hi
  have hall (t : ℝ) : f (cpt t) ∈ (pt ∘ p) '' Icc (-d) d := by
    have hfront := ArcNonconstancy.mapsTo_frontier hf (cpt_mem_unitCircle t)
    have hn := hfront.2
    rw [hf.1.2.1.1.interior_eq] at hn
    exact not_not.mp hn
  have hh (t : ℝ) : ∃ u ∈ Icc (-d) d, pt (p u) = f (cpt t) := by
    have h := hall t
    exact h
  choose g hg he using hh
  have cg : Continuous g := by
    let K := Icc (-d) d
    let φ : K → Sph := fun z => pt (p z)
    have cp : Continuous φ := OnePoint.continuous_coe.comp
      (hc.comp_continuous continuous_subtype_val (fun z : K => z.2))
    have hi' : Function.Injective φ := fun i j h =>
      Subtype.ext (hi i.2 j.2 (OnePoint.coe_injective h))
    let ψ : ℝ → K := fun t => ⟨g t,hg t⟩
    have hψ : Continuous ψ := (cp.isClosedEmbedding hi').isEmbedding.continuous_iff.mpr
      ((hf.2.comp_continuous ArcNonconstancy.continuous_cpt
        (fun t => ArcNonconstancy.unitCircle_subset (cpt_mem_unitCircle t))).congr fun t => (he t).symm)
    exact continuous_subtype_val.comp hψ
  have H (t u : ℝ) (hu : u ∈ Icc (-d) d) (h : f (cpt t) = pt (p u)) : g t = u :=
    hi (hg t) hu (OnePoint.coe_injective ((he t).trans h))
  have hle : -d ≤ d := by linarith
  have hl := left_mem_Icc.mpr hle
  have hr := right_mem_Icc.mpr hle
  obtain ⟨ζ,hζ,hζ'⟩ := exists_circle_preimage hf hdense (y := pt (p (-d)))
    (fun hn => hn ⟨-d,hl,rfl⟩)
  obtain ⟨w,hw,hw'⟩ := exists_circle_preimage hf hdense (y := pt (p d))
    (fun hn => hn ⟨d,hr,rfl⟩)
  have hn : w ≠ ζ := by
    rintro rfl
    have heq := hi hl hr (OnePoint.coe_injective (hζ'.symm.trans hw'))
    linarith
  obtain ⟨β,hβ,hcis⟩ := exists_cis_Ioo hζ hw hn
  have ha := H ζ.arg _ hl (by rw [cpt,cis_arg hζ,hζ'])
  have hb := H β _ hr (by rw [cpt,hcis,hw'])
  have ha' := H (ζ.arg + 2*π) _ hl (by rw [cpt,cis_add_two_pi,cis_arg hζ,hζ'])
  have hm := increasing_bank hf hd hβ.1 hβ.2 cg hg (fun t => (he t).symm) ha hb ha'
  obtain ⟨c,hc',hc0⟩ := intermediate_value_Icc hβ.1.le cg.continuousOn
    (show (0 : ℝ) ∈ Icc (g ζ.arg) (g β) by rw [ha,hb]; exact ⟨by linarith,hd.le⟩)
  have cl := hc'.1.lt_of_ne (by rintro rfl; linarith)
  have cr := hc'.2.lt_of_ne (by rintro rfl; linarith)
  exact ⟨f,g,c,hf,cg,hg,fun t => (he t).symm,hc0,_,Icc_mem_nhds cl cr,hm⟩

end IGBlueprint.Lib.N27_2
