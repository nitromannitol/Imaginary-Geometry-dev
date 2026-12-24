import IGBlueprint.Lib.N78_MueTxt
import IGBlueprint.Lib.N79_1RulRaiFit

/-!
# Node 78.1, `pair_agree_boundary`: the assembly

`reads_unique`: two means with the same table are equal on the domain of the pair. `agree_of_parts`: `AgreeBoundary` (the words of
`pair_agree_boundary`) from the parts of `N78_MueTxt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 N29_1 N29_5Fin N79_1RulWal N79_1RulHld N79_1Rul N79_1Rul.Law N79_1Rul.Rai N79_1Rul.Nea N79_1RulNul
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (E cover map_facts)

variable {p : PairParameters} {I : AnnularCut} {X : DirectedPair} {A : Curve} {e Y Y₁ Y₂ : ℝ}

theorem graph_arm (P : Arm A e I.modulus Y) : N79_1RulOrd.Graph I.modulus A (value A.start) where
  good := by
    refine ⟨P.simple, by rw [P.start]; exact OnePoint.coe_ne_infty _, by rw [P.finish]; exact OnePoint.coe_ne_infty _, ?_, ?_, P.wide.le,
      fun t ht _ => P.re t ht⟩
    · rw [P.start]; show ((e : ℂ) * Complex.I).re = 0; simp
    · rw [P.finish]; show ((I.modulus : ℂ) + (Y : ℂ) * Complex.I).re = _; simp
  inf := P.pole
  start := rfl
  last := P.edge

theorem Rank.arm (R : Rank I X Y₁ Y₂) (i : Bool) : ∃ e Y, Arm (pr X i) e I.modulus Y := by
  cases i; exacts [⟨_, _, R.one⟩, ⟨_, _, R.two⟩]

/-- The exceptional heights are finite in number on a bounded piece of an edge. -/
theorem finite_heights {S : Set ℝ} (hS : S.Finite) (a b : ℝ) :
    {y ∈ Icc a b | y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ S}.Finite := by
  have h0 : 0 < fullTurn := by unfold fullTurn; positivity
  refine ((hS.prod (finite_Icc ⌊a / fullTurn⌋ ⌊b / fullTurn⌋)).image fun q : ℝ × ℤ => q.1 + fullTurn * q.2).subset ?_
  rintro y ⟨⟨h1, h2⟩, h3⟩
  exact ⟨(_, ⌊y / fullTurn⌋), ⟨h3, Int.floor_mono (by gcongr), Int.floor_mono (by gcongr)⟩, by simp⟩

theorem finite_marks (c a b : ℝ) : {y ∈ Icc a b | ∃ j : ℤ, y = c + fullTurn * j}.Finite := by
  have h0 : 0 < fullTurn := by unfold fullTurn; positivity
  refine ((finite_Icc ⌊(a - c) / fullTurn⌋ ⌊(b - c) / fullTurn⌋).image fun j : ℤ => c + fullTurn * j).subset ?_
  rintro y ⟨⟨h1, h2⟩, j, rfl⟩
  have e : (c + fullTurn * j - c) / fullTurn = j := by field_simp; ring
  refine ⟨j, ⟨?_, ?_⟩, rfl⟩
  · have := Int.floor_mono (show (a - c) / fullTurn ≤ (c + fullTurn * j - c) / fullTurn by gcongr)
    rwa [e, Int.floor_intCast] at this
  · have := Int.floor_mono (show (c + fullTurn * j - c) / fullTurn ≤ (b - c) / fullTurn by gcongr)
    rwa [e, Int.floor_intCast] at this

/-- **Two means with the same table are equal**, and the domain has charts from the half plane. -/
theorem reads_unique (hI : I.marked) (o : I.ordered X) {V V' : ℂ → ℝ} (h : Reads p I X V) (h' : Reads p I X V') {x : ℂ}
    (hx : x ∈ pairDomain (I, X)) :
    ∃ φ : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto φ QuantumZipper.H (connectedComponentIn (pairDomain (I, X)) x) ∧
      ∀ ζ ∈ QuantumZipper.H, V (φ ζ) = V' (φ ζ) := by
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  have hE := cover hI
  obtain ⟨w₁, hw₁, rfl⟩ : x ∈ E I '' I.openStrip := by
    rw [R.dom] at hx; exact (off_spec hI R.one).2.1 hx.1
  have hr₁ : w₁ ∈ room I X := ⟨hw₁, hx⟩
  obtain ⟨k, f, g, i, m, n, e, e', Z, Z', S, hG⟩ := exists_seat R hr₁
  have hr := deck_room hr₁ k
  have C := S.comp R hr hG
  have hUe := comp_look R hr
  rw [look_deck] at hUe
  set U := connectedComponentIn (room I X) (deck k w₁) with hU
  have hUc : U ⊆ room I X := connectedComponentIn_subset _ _
  obtain ⟨Γ, hΓ, hUΓ⟩ := C.jordan S.two
  obtain ⟨φ, hc, hi, hd, him, hreal⟩ := exists_chart hΓ
  rw [← hUΓ] at him
  have hmU : MapsTo φ H U := fun x hx => him ▸ ⟨x, hx, rfl⟩
  have hm : MapsTo φ H (room I X) := fun x hx => hUc (hmU hx)
  have hHc : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have rl : ∀ y : ℝ, (y : ℂ) ∈ closure H := fun y => by rw [hHc]; simp
  have hψ : Continuous fun y : ℝ => φ y := hc.comp_continuous Complex.continuous_ofReal rl
  have hψi : Function.Injective fun y : ℝ => φ y := fun x y he => by exact_mod_cast hi (rl x) (rl y) he
  have hcl : closure U = U ∪ Γ := by rw [hUΓ]; exact InteractingSLE.WangWu.closure_jordanIn hΓ
  have hin : ∀ y : ℝ, φ y ∈ closure U := fun y => hcl ▸ Or.inr (hreal y)
  obtain ⟨F, hFf, hpl⟩ := C.places S.two hψ hψi hin fun y hy => (hUΓ ▸ hy : φ y ∈ InteractingSLE.WangWu.jordanIn Γ).1 (hreal y)
  -- the map
  set ψ : ℂ → ℂ := fun z => look I (φ z) with hψd
  have hdψ : DifferentiableOn ℂ ψ H := hE.diff.comp hd fun x hx => (hm hx).1
  have hiψ : InjOn ψ H := fun z hz w hw he => hi (subset_closure hz) (subset_closure hw)
    (S.look_inj hI (C.gap (hmU hz)) (C.gap (hmU hw)) (hm hz).1 (hm hw).1 he)
  have hoH : IsOpen H := QuantumZipper.isOpen_H
  refine ⟨ψ, ⟨hoH, hdψ, hiψ, ?_, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hoH hdψ hiψ hz⟩, ?_⟩
  · rw [show ψ = look I ∘ φ from rfl, image_comp]; exact (congrArg (image (look I)) him).trans hUe
  -- the difference
  set v : ℂ → ℝ := fun z => V (look I (φ z)) - V' (look I (φ z)) with hv
  have hvh : Harmonic H v := fun x hx =>
    N4_1.harmonicAt_comp (m := fun z => V z - V' z) (f := ψ) ((h.harm _ (hm hx).2).sub (h'.harm _ (hm hx).2)) (hdψ.analyticAt (hoH.mem_nhds hx))
  have hgr : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ H → InjOn φ H → MapsTo φ H (room I X) → ∀ r : ℝ,
      N26_2.chartBound (fun z => V (look I (φ z)) - V' (look I (φ z))) r := fun φ h1 h2 h3 r u hu => by
    obtain ⟨c, hc, b⟩ := h.grow φ h1 h2 h3 r u hu
    obtain ⟨c', hc', b'⟩ := h'.grow φ h1 h2 h3 r u hu
    refine ⟨c + c', add_pos hc hc', fun z hz => (abs_sub _ _).trans ?_⟩
    rw [add_mul]; exact add_le_add (b z hz) (b' z hz)
  have hdi : DifferentiableOn ℂ (fun x : ℂ => -x⁻¹) H := fun x hx => ((differentiableAt_inv (ne_zero hx)).neg).differentiableWithinAt
  have hpl' : ∀ {l : Filter ℂ} {c : ℝ} {θ : ℂ → ℂ}, Tendsto (plain p I V ∘ θ) l (𝓝 c) → Tendsto (plain p I V' ∘ θ) l (𝓝 c) →
      Tendsto (fun z => V (look I (θ z)) - V' (look I (θ z))) l (𝓝 0) :=
    fun {l c θ} a b => by
      have := a.sub b
      rw [sub_self] at this
      refine this.congr fun z => ?_
      simp only [Function.comp, plain]; ring
  -- the exceptional points
  obtain ⟨c, hcb⟩ := (C.bdd S.two).exists_norm_le
  have hbd : ∀ y : ℝ, (φ y).im ∈ Icc (-c) c := fun y => by
    have h1 : φ y ∈ closedBall (0 : ℂ) c := closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (hcb z hz)) isClosed_closedBall (hin y)
    exact abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 h1))
  set K : Set ℝ := {y ∈ Icc (-c) c | y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ (I.rightBank.changes : Set ℝ)} ∪
    ({y ∈ Icc (-c) c | ∃ j : ℤ, y = I.driver + fullTurn * j} ∪ {y ∈ Icc (-c) c | ∃ j : ℤ, y = I.force + fullTurn * j}) with hK
  have hKf : K.Finite := (finite_heights (Finset.finite_toSet _) _ _).union ((finite_marks _ _ _).union (finite_marks _ _ _))
  set P : Set ℂ := (fun y : ℝ => vp 0 y) '' K ∪ (fun y : ℝ => vp I.modulus y) '' K with hP
  have hPf : P.Finite := (hKf.image _).union (hKf.image _)
  have hv0 : EqOn v 0 H := by
    refine zero_of_growth hvh (hgr φ hd (hi.mono subset_closure) hm)
      (hgr (fun x => φ (-x⁻¹)) (hd.comp hdi fun x hx => inv_mem hx) (fun x hx y hy he => ?_) fun x hx => hm (inv_mem hx))
      (hFf.union (hPf.preimage hψi.injOn)) fun x hx => ?_
    · exact inv_injective (neg_injective (hi (subset_closure (inv_mem hx)) (subset_closure (inv_mem hy)) he))
    simp only [mem_union, mem_preimage, not_or] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have bank : ∀ (s : Bool) (j : ℤ), (∀ᶠ y : ℝ in 𝓝 x, φ y ∈ (deck j ∘ ext (pr X s)) '' Ioo 0 1) → Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0) :=
      fun s j hj => by
        obtain ⟨e₀, Y₀, Q⟩ := R.arm s
        obtain ⟨d, r, hb⟩ := exists_bank Q hc hi hd (fun z hz => R.sub_clear s (hm hz)) j hj
        obtain ⟨T, a, hF⟩ := exists_fit (graph_arm Q) le_rfl le_rfl hb
        have hmr : MapsTo (fun z => deck (-j) (φ (z + x))) (halfDisk r) (room I X) := fun z hz => by
          refine deck_room (hm ?_) _
          show 0 < (z + (x : ℂ)).im
          rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1
        have h1 := (h.side s d r _ T a hb hmr hF).sub (h'.side s d r _ T a hb hmr hF)
        rw [sub_self] at h1
        have h2 := h1.comp (by have := tendsto_translate (-x) x; rwa [add_neg_cancel, Complex.ofReal_zero] at this)
        refine h2.congr fun y => ?_
        have e1 : look I (deck (-j) (φ (y + ((-x : ℝ) : ℂ) + x))) = look I (φ y) := by
          rw [look_deck]; congr 2; push_cast; ring
        simp only [Function.comp, plain, e1, hv]; ring
    rcases hpl x hx1 with ⟨h1, h2⟩ | h1 | h1
    · have ha : Away X (φ x) := fun s j hj => by
        obtain ⟨e₀, Y₀, Q⟩ := R.arm s
        obtain ⟨t, ht⟩ := Q.range_iff.2 (Or.inr (Or.inl hj))
        have off : φ x ∉ range (deck (-j) ∘ ext (pr X s)) := by
          obtain ⟨q1, q2⟩ := S.free h1
          have k1 : ∀ k : ℤ, φ x ∉ range (deck k ∘ ext (pr X i)) := fun k => by
            have := q1 (k - m); rwa [S.hf, deck_comp, sub_add_cancel] at this
          have k2 : ∀ k : ℤ, φ x ∉ range (deck k ∘ ext (pr X (!i))) := fun k => by
            have := q2 (k - n); rwa [S.hg, deck_comp, sub_add_cancel] at this
          by_cases hs : s = i
          · rw [hs]; exact k1 _
          · rw [show s = !i by cases s <;> cases i <;> simp_all]; exact k2 _
        refine off ⟨t, ?_⟩
        show deck (-j) (ext (pr X s) t) = _
        rw [ht, deck_back]
      have hto : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝[I.openStrip] (φ x)) := tendsto_nhdsWithin_iff.2
        ⟨(hc x (rl x)).mono_left (nhdsWithin_mono _ subset_closure), by filter_upwards [self_mem_nhdsWithin] with y hy using (hm hy).1⟩
      have hyb := hbd x
      rcases h2 with h2 | h2
      · have e1 : φ x = ((φ x).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h2]
        have e2 : φ x = vp 0 (φ x).im := by rw [e1]; simp [vp]
        have hn : (φ x).im ∉ K := fun hh => hx2 (Or.inl ⟨_, hh, e2.symm⟩)
        have hn' : ∀ j : ℤ, (φ x).im ≠ I.driver + fullTurn * j ∧ (φ x).im ≠ I.force + fullTurn * j := fun j =>
          ⟨fun q => hn (Or.inr (Or.inl ⟨hyb, j, q⟩)), fun q => hn (Or.inr (Or.inr ⟨hyb, j, q⟩))⟩
        have a1 := h.bank _ hn' (e1 ▸ ha)
        have a2 := h'.bank _ hn' (e1 ▸ ha)
        rw [← e1] at a1 a2
        exact hpl' (a1.comp hto) (a2.comp hto)
      · have e1 : φ x = (I.modulus : ℂ) + ((φ x).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h2]
        have e2 : φ x = vp I.modulus (φ x).im := by rw [e1]; simp [vp]
        have hn : (φ x).im ∉ K := fun hh => hx2 (Or.inr ⟨_, hh, e2.symm⟩)
        have hn' : (φ x).im - fullTurn * (⌊(φ x).im / fullTurn⌋ : ℤ) ∉ I.rightBank.changes := fun q => hn (Or.inl ⟨hyb, q⟩)
        have a1 := h.edge _ hn' (e1 ▸ ha)
        have a2 := h'.edge _ hn' (e1 ▸ ha)
        rw [← e1] at a1 a2
        exact hpl' (a1.comp hto) (a2.comp hto)
    · exact bank i m (by rwa [← S.hf])
    · exact bank (!i) n (by rwa [← S.hg])
  exact fun ζ hζ => sub_eq_zero.1 (hv0 hζ)

/-- **The parts give the table of both descriptions.** -/
theorem reads_of (h1 : HarmStep) (h2 : HeldSideStep) (h3 : MoveSideStep) (h4 : BankStep) (h5 : EdgeStep) (h6 : GrowStep)
    (hp : p.good) (hI : I.marked) (o : I.ordered X) (hb : Bare X) (j : Bool) (hr : Runs p I X j) :
    Reads p I X (pairValue p I j X) where
  harm := h1 p hp I hI X o hb j
  side := fun i => by
    have a := h2 p hp I hI X o hb j
    have b := h3 p hp I hI X o hb j hr
    by_cases h : i = j
    · rw [h]; exact a
    · rw [show i = !j by cases i <;> cases j <;> simp_all]; exact b
  bank := h4 p hp I hI X o hb j
  edge := h5 p hp I hI X o hb j
  grow := h6 p hp I hI X o hb j

/-- **`pair_agree_boundary` from the parts.** The difference is even 0. -/
theorem agree_of_parts (h0 : BareStep) (h1 : HarmStep) (h2 : HeldSideStep) (h3 : MoveSideStep) (h4 : BankStep) (h5 : EdgeStep) (h6 : GrowStep) :
    N78_Mhd.AgreeBoundary := by
  intro p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML
  filter_upwards [h0 p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hpos
  filter_upwards [hz hpos] with B ⟨hI, o, hb, hr⟩ w hw
  have R := fun i => reads_of h1 h2 h3 h4 h5 h6 hp hI o hb i (hr i)
  obtain ⟨φ, hφ, he⟩ := reads_unique hI o (R false) (R true) hw
  refine ⟨φ, hφ, ⟨0, fun ζ hζ => by rw [he ζ hζ, sub_self, abs_zero]⟩, ∅, fun x _ => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [he ζ hζ, sub_self]

end IGBlueprint.Lib.N78_Mue
