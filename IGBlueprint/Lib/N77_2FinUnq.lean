import IGBlueprint.Lib.N77_2FinCds
import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 77.2: the ray of a path is unique, and the second path after the last contact

`eta_unique`: two transient generated rays with the same path have the same trace in the capacity clock.
`Cuts.contact_at`: a double point of the path is a contact of the line with its next translate.
`third`: at a tip visited once the second path has a final piece in the closed exterior which starts at the start of the outer arcs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- **The path determines the ray in the capacity clock.** -/
theorem eta_unique {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (ht' : Tendsto e'.η atTop (Bornology.cobounded ℂ)) (hp : e.path = e'.path) : e.η = e'.η := by
  obtain ⟨κ,hκ⟩ := exists_kap hg ht
  obtain ⟨κ',hκ'⟩ := exists_kap hg' ht'
  funext t
  obtain ⟨t',h1⟩ := hκ'.onto (κ t) (hκ.mem t)
  have h2 : e.prefixTo t = e'.prefixTo t' := by rw [←hκ.part_eq t,←hκ'.part_eq t',h1,hp]
  have h3 : e.trace t = e'.trace t' := by
    have := congrArg Curve.trace h2
    rw [trace_prefix hg,trace_prefix hg'] at this
    exact OnePoint.coe_injective.image_injective this
  have h4 := (N24_5Ray.atTip_of_generated hg t).1
  have h5 := (N24_5Ray.atTip_of_generated hg' t').1
  rw [←h3] at h5
  have h0 : (0 : ℂ) ∈ e.trace t := Or.inl rfl
  have h6 := N24_5Ray.exp_le_of_reciprocalDisk h0 h4 h5
  have h7 := N24_5Ray.exp_le_of_reciprocalDisk h0 h5 h4
  obtain rfl : t = t' := by have := Real.exp_injective (le_antisymm h6 h7); linarith
  have h8 := hκ.run t
  rw [hp,←h1,hκ'.run] at h8
  exact (OnePoint.coe_injective h8).symm

namespace Cuts
variable {f : ℝ → ℂ} (h : Cuts f)
include h

theorem next_gt : ∀ (m : ℕ) {u v : ℝ}, f u = deck (m+1 : ℕ) (f v) → u < v → ∃ t < v, f t = deck 1 (f v) := by
  intro m
  induction m with
  | zero => intro u v e hu; exact ⟨u,hu,by simpa using e⟩
  | succ m ih =>
    intro u v e hu
    obtain ⟨u₁,e₁⟩ := h.next (n := ((m+1+1 : ℕ) : ℤ)) (by push_cast; omega) e
    have e₂ : f u₁ = deck (m+1 : ℕ) (f v) := by
      have h2 := congrArg (deck (-1)) (e₁.symm.trans e)
      rw [deck_cancel,deck_add] at h2
      rw [h2]; congr 1; push_cast; ring
    rcases lt_trichotomy u₁ v with h1 | h1 | h1
    · exact ih e₂ h1
    · subst h1
      exact absurd (by rw [deck_zero_comp]; exact e₂ : (deck 0 ∘ f) u₁ = deck (m+1 : ℕ) (f u₁))
        (N29_5Fin.deck_ne (by push_cast; omega) _)
    · obtain ⟨u₂,e₃⟩ := h.next (n := ((m+1 : ℕ) : ℤ)) (by push_cast; omega) e₂
      have h3 := contact_order h.line (proper_deck h.line 1) h.below (x := u) (y := u₁) (x' := u₁) (y' := u₂) e₁ e₃ (hu.trans h1)
      exfalso
      have key : ∀ (i : ℕ) (a : ℝ), v < a → f a = deck (i+1 : ℕ) (f v) → (∃ b, a < b ∧ f a = deck 1 (f b)) → False := by
        intro i
        induction i with
        | zero =>
          rintro a ha ea ⟨b,hb,eb⟩
          have : f b = f v := by
            have h5 := congrArg (deck (-1)) (eb.symm.trans ea)
            rw [deck_cancel] at h5
            simpa [deck_cancel] using h5
          exact absurd (h.line.inj this) (ha.trans hb).ne'
        | succ i ih2 =>
          rintro a ha ea ⟨b,hb,eb⟩
          have eb' : f b = deck (i+1 : ℕ) (f v) := by
            have h5 := congrArg (deck (-1)) (eb.symm.trans ea)
            rw [deck_cancel,deck_add] at h5
            rw [h5]; congr 1; push_cast; ring
          obtain ⟨c,ec⟩ := h.next (n := ((i+1 : ℕ) : ℤ)) (by push_cast; omega) eb'
          exact ih2 b (ha.trans hb) eb' ⟨c,contact_order h.line (proper_deck h.line 1) h.below
            (x := a) (y := b) (x' := b) (y' := c) eb ec hb,ec⟩
      exact key m u₁ h1 e₂ ⟨u₂,h3,e₃⟩

/-- **A double point is a contact with the next translate.** -/
theorem contact_at {u v : ℝ} (huv : u < v) (he : Complex.exp (f u) = Complex.exp (f v)) :
    (∃ t < v, f v = deck 1 (f t)) ∨ ∃ t < v, f t = deck 1 (f v) := by
  obtain ⟨n,hn⟩ := exp_eq_deck he
  rcases lt_trichotomy n 0 with h1 | h1 | h1
  · left
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = -(m+1 : ℕ) := ⟨(-n-1).toNat,by push_cast; omega⟩
    refine h.next_lt m (u := u) ?_ huv
    rw [hn,deck_add]; simp [deck]
  · subst h1
    exact absurd (h.line.inj (by simpa [deck] using hn)) huv.ne
  · right
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = (m+1 : ℕ) := ⟨(n-1).toNat,by push_cast; omega⟩
    exact h.next_gt m hn huv

end Cuts

theorem start_portion {e : PlaneRay} (hη : Continuous e.η) (s t : ℝ) : (e.portion s t).start = pt (e.η s) := by
  have h1 : Continuous fun u => pt (e.η (s+(t-s)*u)) := OnePoint.continuous_coe.comp (hη.comp (by fun_prop))
  unfold PlaneRay.portion
  rw [N4_3Rep.start_ofFun h1.continuousOn]
  simp

theorem start_prefix {e : PlaneRay} (hg : e.generated) (s : ℝ) : (e.prefixTo s).start = pt 0 := by
  have h1 : e.prefixTo s = Curve.ofFun fun x => pt (N24_5Ray.arcFun e s x) := by
    unfold PlaneRay.prefixTo N24_5Ray.arcFun
    congr 1; funext x
    split_ifs <;> rfl
  have h2 : ContinuousOn (fun x => pt (N24_5Ray.arcFun e s x)) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (N24_5Ray.continuousOn_arcFun hg s)
  rw [h1,N4_3Rep.start_ofFun h2]
  simp [N24_5Ray.arcFun]

/-- The third clause for given rays over the two lines. -/
theorem third_of {f k : ℝ → ℂ} (h : Mid f k) {e d : PlaneRay} {c b : ℝ ≃o ℝ} (he : Rep e)
    (hη : ∀ t, e.η t = Complex.exp (f (c t))) (hd : d.generated) (hdt : Tendsto d.η atTop (Bornology.cobounded ℂ))
    (hdη : ∀ t, d.η t = Complex.exp (k (b t))) {s : ℝ} (hf : ∀ q < s, e.η q ≠ e.η s) (hs : e.banksAt s) :
    ∃ t ∈ unitInterval, (d.path.part t 1).trace ⊆ closure (e.domain s) ∧ (d.path.part t 1).start = (e.outerArc s .left).start := by
  have hec := N24_5.continuous_η_of_generated he.gen
  obtain ⟨-,⟨hR,ho⟩ | ⟨v,u,σ,hv,hu,-,ho,ho'⟩⟩ := hs
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_,?_⟩
    · rw [closure_fresh he fun r hr q hq he' => ?_]
      · exact subset_univ _
      · rcases hr.eq_or_lt with h1 | h1
        · subst h1; exact hf q hq he'
        · have h2 : r ∈ ({v | v < s ∧ ∃ u < v, e.η u = e.η v} : Set ℝ) := ⟨h1,q,hq,he'⟩
          rw [hR] at h2; exact h2
    · obtain ⟨κ,hκ⟩ := exists_kap hd hdt
      rw [ho,start_prefix he.gen,N1_1J.part_start,hκ.run0]
  · obtain ⟨κ,hκ⟩ := exists_kap hd hdt
    have huv : u < v := hu.1.1
    have heq : e.η u = e.η v := hu.1.2
    have hstart : (e.outerArc s .left).start = pt (e.η v) := by
      cases σ with
      | left => rw [ho,start_portion hec,heq]
      | right => exact (congrArg Curve.start ho').trans (start_portion hec _ _)
    -- the contact on the second line
    obtain ⟨x,t₁,t₂,h1,h2,hm,hx⟩ : ∃ x t₁ t₂, k x = f t₁ ∧ k x = deck 1 (f t₂) ∧ max t₁ t₂ = c v ∧ Complex.exp (k x) = e.η v := by
      rcases h.cf.contact_at (c.strictMono huv) (by rw [←hη,←hη,heq]) with ⟨t,ht,h1⟩ | ⟨t,ht,h1⟩
      · obtain ⟨x,hx⟩ := h.contact h1
        exact ⟨x,c v,t,hx,hx.trans h1,max_eq_left ht.le,by rw [hx,hη]⟩
      · obtain ⟨x,hx⟩ := h.contact h1
        exact ⟨x,t,c v,hx,hx.trans h1,max_eq_right ht.le,by rw [hx,h1,N29_5Fin.exp_deck,hη]⟩
    have hD : Ex (Complex.exp ∘ f) (c v) = e.domain v := by
      have h3 : seg (Complex.exp ∘ f) (c v) = e.trace v := by
        unfold seg PlaneRay.trace
        congr 1
        ext z
        constructor
        · rintro ⟨r,hr,rfl⟩
          refine ⟨c.symm r,?_,by rw [hη,OrderIso.apply_symm_apply]; rfl⟩
          exact c.le_iff_le.1 (by rw [OrderIso.apply_symm_apply]; exact hr)
        · rintro ⟨r,hr,rfl⟩
          exact ⟨c r,c.monotone hr,(hη r).symm⟩
      rw [Ex,h3]; rfl
    have hclo : closure (e.domain v) ⊆ closure (e.domain s) := closure_after he huv heq hv.1.1.le fun r hr hrs q hq he' => by
      rcases hrs.eq_or_lt with h3 | h3
      · subst h3; exact hf q hq he'
      · exact absurd (hv.2 ⟨h3,q,hq,he'⟩) (not_le.2 hr)
    have hm' := hκ.mem (b.symm x)
    refine ⟨κ (b.symm x),⟨hm'.1.le,hm'.2.le⟩,?_,?_⟩
    · rw [N15_1.trace_part _ hm'.1.le hm'.2.le le_rfl]
      rintro _ ⟨y,hy,rfl⟩
      rcases hy.2.eq_or_lt with h3 | h3
      · rw [h3,hκ.run1]; exact subset_closure (N21_3.pole_mem_unboundedComp _)
      · obtain ⟨r,rfl⟩ := hκ.onto y ⟨hm'.1.trans_le hy.1,h3⟩
        rw [hκ.run,hdη]
        have h4 : x ≤ b r := by
          have := b.monotone (hκ.mono.le_iff_le.1 hy.1)
          rwa [OrderIso.apply_symm_apply] at this
        have h5 := h.tail h1 h2 h4
        rw [hm,hD] at h5
        exact hclo h5
    · rw [hstart,N1_1J.part_start,hκ.run,hdη,OrderIso.apply_symm_apply,hx]

/-- **The third clause at a tip visited once.** -/
theorem third {a b : Passage} {A B : Curve} (h : orderedLifts a b (A,B)) {s : ℝ} (hs : singleTip' A s) :
    let e := coordinateRay' A
    ∃ t ∈ unitInterval, (B.part t 1).trace ⊆ closure (e.domain s) ∧ (B.part t 1).start = (e.outerArc s .left).start := by
  intro E
  have hM := mid_of_ordered h
  obtain ⟨e,c,he,hr,hη,hA⟩ := stub_of_lift hM.cf h.1
  obtain ⟨d,b',hd,-,hdη,hB⟩ := stub_of_lift hM.ck h.2.1
  obtain ⟨h1,h2,h3,h4⟩ := he.chosen hA
  have hE : E.η = e.η := eta_unique h1 he.gen h2 he.top (h3.trans hA.symm)
  have hRE : Rep E := ⟨h1,fun t => by rw [hE]; exact hr.ne t,by rw [hE]; exact hr.lift⟩
  have hf : ∀ q < s, E.η q ≠ E.η s := by
    intro q hq hqs
    obtain ⟨κ,hκ⟩ := exists_kap h1 h2
    have hc : capTime' E A s = κ s := by have := hκ.capTime_eq s; rwa [h3] at this
    have h5 : κ q ∈ A.times (pt (E.η s)) := by
      refine ⟨⟨(hκ.mem q).1.le,(hκ.mem q).2.le⟩,?_⟩
      have := hκ.run q
      rw [h3] at this
      rw [this,hqs]
    have h6 : A.times (pt (E.η s)) = {capTime' E A s} := hs
    rw [h6,hc] at h5
    exact (hκ.mono hq).ne h5
  have := third_of hM hRE (fun t => by rw [hE]; exact hη t) hd.gen hd.top hdη hf (h4 s hs)
  rwa [hB] at this

end IGBlueprint.Lib.N77_2Fin
