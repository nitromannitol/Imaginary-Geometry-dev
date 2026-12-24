import IGBlueprint.Lib.N11_4TgdLbl
import IGBlueprint.Lib.N11_4TgdPts
import IGBlueprint.Lib.N11_4TgdTxt
import IGBlueprint.Lib.N11_4TfaAll
import IGBlueprint.Lib.N11_4TtpFin
import IGBlueprint.Lib.N11_4RokTip

/-! # Node 11.4: the readings of the alternative chord

`trimAltRead_redraw : TrimAltReadStep .redraw`. The chord `x` and the alternative chord have the same gates and the same part next to the gates; they form a `Two` with the crossing of the first box,
the trimmed flanks and the hull of the other end. The weights are the same functions of the seen point (`weights`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart
open IGBlueprint.Lib.N11_4Tgb (NearSetup NearCompleted)

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The trimmed flank on the side `s` of the chart. -/
def Tr (J₀ J₁ : Junction) (x : MidChord) (s : Side) : Set Sph := ((trim J₀ J₁ .redraw x).2.1 (departSide J₀.e s)).trace

theorem tr_iff {q : Sph} : q ∈ ⋃ s, Tr J₀ J₁ x s ↔ q ∈ ⋃ t, ((trim J₀ J₁ .redraw x).2.1 t).trace := by
  constructor
  · intro h; obtain ⟨s, hs⟩ := mem_iUnion.1 h; exact mem_iUnion.2 ⟨_, hs⟩
  · intro h
    obtain ⟨t, ht⟩ := mem_iUnion.1 h
    obtain ⟨s, rfl⟩ := N11_4Ttp.depart_onto J₀.e t
    exact mem_iUnion.2 ⟨s, ht⟩

/-- A good chord with two clear gates is a `Ch`. -/
theorem ch_of {d : ChordData} (hd : d.good) {P : Fin 2 → ℂ → Sph} {H C : Set Sph} {e : Sph} (cl : ∀ i, ClearPic d (P i))
    (disj : Disjoint (P 0 '' withRails) (P 1 '' withRails)) (clH : IsClosed H) (offH : ∀ i, Disjoint (P i '' withRails) H)
    (sides : ∀ i, ∀ w ∈ rect, P i w ∈ Wp d.region P ↔ w.re < 0) (pol : d.goal = e) (eH : e ∈ H)
    (far : ∀ᶠ w in 𝓝[half] pole, d.f w ∈ Wp d.region P) (near : ∀ᶠ w in 𝓝[half] (pt 0), d.f w ∈ Up d.region P H)
    (tip : d.f (pt 0) ∈ C) (uniq : ∀ w ∈ closure half, d.f w = d.f (pt 0) → w = pt 0) : ∃ g, Ch d.f d.region P g H C e := by
  choose g hg eg using fun i => N11_4.exists_rails hd (cl i).cont (cl i).inj (cl i).maps (cl i).off
  exact ⟨g,
    { ext := hd.2.1, sub := hd.2.2, cont := fun i => (hg i).cont, inj := fun i => (hg i).inj, maps := fun i => (hg i).maps
      rails := fun i z hz => by
        obtain ⟨s, y, hy, e, -⟩ := (hg i).rails z hz
        refine ⟨y, ?_, e⟩
        rintro rfl
        have hy : 0 < s.sign * (0 : ℝ) := hy
        rw [mul_zero] at hy; exact lt_irrefl _ hy
      eq := fun i z hz => eg i hz
      injP := fun i => (cl i).inj
      disj := disj, clH := clH, offH := offH, sides := sides, pol := pol, eH := eH, far := far, near := near, tip := tip, uniq := uniq }⟩

theorem mem_ray {s : Side} {a : ℝ} (ha : 0 < a) : s.sign * a ∈ s.ray := by show 0 < s.sign * (s.sign * a); rwa [sgn_sgn]

theorem same_of {a b : ChordData} {u v : Sph} (h : Pair a.w.cum b.w.cum u v) : a.sameReading b u v := by
  rcases h with h | ⟨s, y, y0, z, z0, e1, e2, e3⟩
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨s, _, mem_ray y0, _, mem_ray z0, e1, e2, ?_⟩)
    rwa [abs_sgn, abs_sgn, abs_of_pos y0, abs_of_pos z0]

/-- The region of the alternative chord misses the crossing and the trimmed flanks. -/
theorem alt_off {x₀ : MidChord} {R : Curve} {q : Sph}
    (hq : q ∈ dilation (Real.exp (-midS J₁ .redraw (trim J₀ J₁ .redraw x))) '' trimU J₀ J₁ .redraw x₀ R (trim J₀ J₁ .redraw x)) :
    q ∉ Cr J₀ x ∪ ⋃ s, Tr J₀ J₁ x s := by
  obtain ⟨p, hp, rfl⟩ := hq
  have h1 : p ∉ trimK J₀ J₁ .redraw x₀ R (trim J₀ J₁ .redraw x) := connectedComponentIn_subset _ _ hp
  set S := midS J₁ .redraw (trim J₀ J₁ .redraw x) with hS
  have one : ∀ p : Sph, dilation 1 p = p := fun p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v => show ((((1 : ℝ) : ℂ) * v : ℂ) : Sph) = (v : Sph); rw [Complex.ofReal_one, one_mul]
  have back : dilation (Real.exp S) (dilation (Real.exp (-S)) p) = p := by
    rw [dilation_dilation, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one]
  rintro (h | h)
  · obtain ⟨y, hy, e⟩ := h
    refine h1 (Or.inl (Or.inr ⟨y, Or.inr hy, ?_⟩))
    rw [← back, ← e, dilation_dilation, ← Real.exp_add]
    show dilation (Real.exp (J₀.e.sign * (x.D₀ + (J₀.box .redraw).off) + S)) y = _
    rw [add_comm]; rfl
  · obtain ⟨t, ht⟩ := mem_iUnion.1 (tr_iff.1 h)
    exact h1 (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, _, ht, back⟩))))

/-- **The weights** of the two chords at one seen point. -/
theorem weights (E : MidChord.Ends J₀ J₁) (hfar : J₀.FarArc .redraw) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) {Φ : MidRec → SphereMap}
    {s : Side} {a b : ℝ} (ha : 0 < a) (e : x.d.f (realPt (s.sign * a)) = midF J₁ .redraw Φ (trim J₀ J₁ .redraw x) (realPt (s.sign * b)))
    (h1 : x.d.f (realPt (s.sign * a)) ∈ Cr J₀ x ∪ ⋃ s, Tr J₀ J₁ x s) (h2 : x.d.f (realPt (s.sign * a)) ∈ x.P.trace → x.d.f (realPt (s.sign * a)) ∈ Cr J₀ x) :
    x.d.w.cum s a = farG J₀ J₁ .redraw ρ r₀ r₁ Φ (trim J₀ J₁ .redraw x) s b := by
  have hL₀ := E.ok₀.pos
  have hL₁ := E.ok₁.pos
  have hu : s.sign * a ∈ s.ray := mem_ray ha
  have ab : |s.sign * a| = a := by rw [abs_sgn, abs_of_pos ha]
  have R₀ := ok.readings₀ s _ hu
  have R₁ := ok.readings₁ s _ hu
  have O₀ := ok.off_path s _ hu
  have O₁ := ok.off_flanks s _ hu
  rw [ab] at R₀ R₁ O₀ O₁
  set p := x.d.f (realPt (s.sign * a)) with hp
  have cT : p ∈ Cr J₀ x → p ∉ ⋃ t, (x.c t).trace := fun h k => by
    obtain ⟨t, ht⟩ := mem_iUnion.1 k
    exact cr_flank E.ok₀ hfar ok hx h t ht
  have cT' : p ∈ Cr J₀ x → p ∉ ⋃ t, ((trim J₀ J₁ .redraw x).2.1 t).trace := fun h k => by
    obtain ⟨t, ht⟩ := mem_iUnion.1 k
    exact cT h (mem_iUnion.2 ⟨t, trim_flank_sub J₀ J₁ .redraw x t ht⟩)
  have nT : p ∉ Cr J₀ x → p ∈ ⋃ t, ((trim J₀ J₁ .redraw x).2.1 t).trace := fun h => tr_iff.1 (h1.resolve_left h)
  have mc : movedCross J₀ .redraw (trim J₀ J₁ .redraw x) = Cr J₀ x := rfl
  have on : ∀ ρ' : Side → Sph → ℝ, p ∉ Cr J₀ x → midG J₁ .redraw ρ' Φ (trim J₀ J₁ .redraw x) s b = ρ' s p := fun ρ' h => by
    unfold midG; rw [← e]; exact ite_eq_left (nT h)
  have off : ∀ ρ' : Side → Sph → ℝ, p ∈ Cr J₀ x → midG J₁ .redraw ρ' Φ (trim J₀ J₁ .redraw x) s b = 0 := fun ρ' h => by
    unfold midG; rw [← e]; exact ite_eq_right (cT' h)
  unfold farG
  rw [← e]
  split_ifs with k1 k2 k3
  · refine R₁ ?_
    refine (N11_4F.near_dil _ _ _ _).2 (N11_4Rdn.near_mono ?_ k1)
    have := N11_4Tff.off_le E.ok₁ .redraw
    show -(20 * J₁.L) + (x.D₁ + _) ≤ x.D₁ - 12 * J₁.L
    linarith
  · have h3 : p ∈ Cr J₀ x := k3
    rw [off _ h3]
    refine (R₀ ((N11_4F.near_dil _ _ _ _).2 (N11_4Rdn.near_mono ?_ k2))).2 (cT h3)
    show -(20 * J₀.L) + (x.D₀ + _) ≤ x.D₀ + _ - 20 * J₀.L
    linarith
  · refine (R₀ ((N11_4F.near_dil _ _ _ _).2 (N11_4Rdn.near_mono ?_ k2))).1 fun k => k3 (h2 k)
    show -(20 * J₀.L) + (x.D₀ + _) ≤ x.D₀ + _ - 20 * J₀.L
    linarith
  · by_cases h3 : p ∈ Cr J₀ x
    · rw [off _ h3]; exact O₁ (cT h3)
    · rw [on _ h3]; exact O₀ fun k => h3 (h2 k)

/-- **The readings of the alternative chord.** -/
theorem trimAltRead_redraw : TrimAltReadStep .redraw := by
  intro J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL N B phys W x₀ R Φ setup x ok hx hw hreg a
  have hfar : J₀.FarArc .redraw := hL.1
  have gate := setup.gates x ok hx
  have hn := setup.normal x ok hx
  obtain ⟨ga, ra⟩ := farAlt_good (J₀ := J₀) (J₁ := J₁) (κ := .redraw) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) (x₀ := x₀) (R := R (trim J₀ J₁ .redraw x))
    hn (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1) hw.ready
  have hsg := farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := .redraw) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) (x₀ := x₀)
    (R := R (trim J₀ J₁ .redraw x)) ok hn
  obtain ⟨G, pic, -, -, -, hG⟩ := N11_4Tfa.farGateStepW_redraw J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  have late := (hG x ok hx).2.late
  obtain ⟨split, crP, -, tipC⟩ := path_split E.ok₀ ok
  have offH : ∀ i, Disjoint (phys (x.key J₀ J₁ .redraw) i '' withRails) (hull J₁ .redraw x.D₁) := fun i => (gate.offHull i).mono_right subset_union_right
  -- the tip is seen once by both charts
  have u₀ : ∀ w ∈ closure half, x.d.f w = x.d.f (pt 0) → w = pt 0 := fun w hw e =>
    N11_4Ttp.trimTip_redraw J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x ok hx w hw e
  have u₁ : ∀ w ∈ closure half, a.f w = a.f (pt 0) → w = pt 0 := fun u hu h => by
    have h : dilation (Real.exp (-midS J₁ .redraw (trim J₀ J₁ .redraw x))) (Φ (trim J₀ J₁ .redraw x) u) =
        dilation (Real.exp (-midS J₁ .redraw (trim J₀ J₁ .redraw x))) (Φ (trim J₀ J₁ .redraw x) (pt 0)) := h
    have h'' := congrArg (dilation (Real.exp (midS J₁ .redraw (trim J₀ J₁ .redraw x)))) h
    have one : ∀ p : Sph, dilation 1 p = p := fun p => by
      induction p using OnePoint.rec with
      | infty => rfl
      | coe v => show ((((1 : ℝ) : ℂ) * v : ℂ) : Sph) = (v : Sph); rw [Complex.ofReal_one, one_mul]
    rw [dilation_dilation, dilation_dilation, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one, one, hn.2.1] at h''
    exact fibre_unique_of_local hn.1 (trimU_subset J₀ J₁ .redraw x₀ _ _) (setup.done x ok hx).geom.tip hu zero_mem_closure_half h'' hn.2.1
  have tip₀ : x.d.f (pt 0) ∈ Cr J₀ x := by rw [show x.d.f (pt 0) = x.P.finish from ok.tip]; exact tipC
  have tips : x.d.f (pt 0) = a.f (pt 0) := hsg.1.symm
  have cH := N11_4Tff.hull_closed E.ok₁ .redraw x.D₁
  have eH := N11_4Tff.end_hull J₁ .redraw x.D₁
  obtain ⟨g₀, c₀⟩ := ch_of (C := Cr J₀ x) ok.good gate.clear gate.disj cH offH gate.sides ok.goal eH gate.far₀ gate.near₀ tip₀ u₀
  have same : Up a.region (phys (x.key J₀ J₁ .redraw)) (hull J₁ .redraw x.D₁) = Up x.d.region (phys (x.key J₀ J₁ .redraw)) (hull J₁ .redraw x.D₁) := hreg.same
  obtain ⟨g₁, c₁⟩ := ch_of (d := a) (C := Cr J₀ x) ga hreg.clearAlt gate.disj cH offH hreg.sidesAlt hsg.2 eH hreg.far₁ (same.symm ▸ hreg.near₁) (tips ▸ tip₀) u₁
  have regS : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    obtain ⟨z, -, e⟩ := ok.region; rw [e]; exact connectedComponentIn_subset _ _
  have T : Two x.d.f a.f x.d.region a.region (phys (x.key J₀ J₁ .redraw)) g₀ g₁ (hull J₁ .redraw x.D₁) (Cr J₀ x) (Tr J₀ J₁ x) (J₁.e.turn (pt 0)) :=
    { c₀ := c₀, c₁ := c₁, same := same, tips := tips, clC := cr_closed, cnC := cr_conn
      clT := fun s => (N4_1.isCompact_trace _).isClosed
      cnT := fun s => isPreconnected_Icc.image _ (N1_2.continuousOn_run _)
      CH := disjoint_left.2 fun q hq => cr_hull E ok hq
      CT := fun s => disjoint_left.2 fun q hq k => cr_flank E.ok₀ hfar ok hx hq _ (trim_flank_sub J₀ J₁ .redraw x _ k)
      eT := fun s => trim_end E ok hx _
      off₀ := disjoint_left.2 fun q hq k => (regS k).2 (hq.elim (fun h => Or.inr (crP h)) fun h => by
        obtain ⟨t, ht⟩ := mem_iUnion.1 h
        exact Or.inl (mem_iUnion.2 ⟨_, trim_flank_sub J₀ J₁ .redraw x _ ht⟩))
      off₁ := disjoint_left.2 fun q hq k => alt_off (ra ▸ k) hq
      rl := fun i z hz => (gate.rails i z hz).elim (fun h => Or.inr (tr_iff.2 h)) Or.inl
      see := fun s r hr hcl => by
        rcases ok.banks s ⟨_, ⟨_, mem_ray hr, rfl⟩, rfl⟩ with h | h
        · exact (gate.short₀ _ ⟨closure_mono Ch.up_wp hcl, h⟩).elim (fun k => Or.inl (Or.inr k)) fun k => Or.inr (late _ k)
        · exact Or.inl (Or.inl (gate.pathOnly ⟨hcl, h⟩)) }
  -- the weights
  obtain ⟨w, ⟨F, hF⟩, hlen, -⟩ := hw.word
  have hG' : ∀ s r, 0 ≤ r → r ∉ F → farG J₀ J₁ .redraw ρ r₀ r₁ Φ (trim J₀ J₁ .redraw x) s r = a.w.cum s r := fun s r hr hrF => by
    rw [hF s r hr hrF]
    exact (farAlt_cum (J₀ := J₀) (J₁ := J₁) (κ := .redraw) (ρ := ρ) (r₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) _ w hlen F hF s hr).symm
  have val : ∀ s a' b', 0 < a' → 0 < b' → x.d.f (realPt (s.sign * a')) = a.f (realPt (s.sign * b')) →
      x.d.f (realPt (s.sign * a')) ∈ Good x.d.region (phys (x.key J₀ J₁ .redraw)) (hull J₁ .redraw x.D₁) (Cr J₀ x) (Tr J₀ J₁ x) →
      x.d.w.cum s a' = farG J₀ J₁ .redraw ρ r₀ r₁ Φ (trim J₀ J₁ .redraw x) s b' := fun s a' b' ha hb e gd => by
    refine weights E hfar ok hx ha e gd.1 fun hP => ?_
    rcases gd.2.2 with k | ⟨i, k⟩
    · exact gate.pathOnly ⟨k, hP⟩
    · exact (split _ hP).resolve_right fun h => disjoint_left.1 (gate.offPast i) k h
  have rc₀ := N11_4Rok.cum_right x.d.w
  have rc₁ := N11_4Rok.cum_right a.w
  refine ⟨fun i z hz u v hu hv => same_of (T.gates rc₀ rc₁ hG' val hz hu hv), fun l _ hl u hu v hv p hp lp lu lv => same_of (T.along rc₀ rc₁ hG' val hl hu hv hp lp lu lv)⟩

end IGBlueprint.Lib.N11_4Tgd
