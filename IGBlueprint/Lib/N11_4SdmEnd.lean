import IGBlueprint.Lib.N11_4SdmWrk

/-! # Node 11.4, the middle of a walk: the first and the last states of the good arcs

`Desc j w a z σ`: for the good arc `w` and the gate `j`, `a` is the first state, `z` the last one with the stroke `σ` (for the gate beside the box the
first one again), and the laws in the gate are those of these records. `Pick.desc`: they exist. `Pick.low`: `Works.low`; `Pick.close`: `Tele.Close`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row)

variable {A : Scheme}

/-- The first and the last records of a good arc, for one gate; `M` are the laws. -/
structure Desc [Tall] (Φ : Strand A) (N₀ : ℕ) (B₀ δ : ℝ) (C : Fin 3 → Pt → Comparison 1) (r : Rule Ref) (M : Bool → Env × Curve → Measure (Row 1))
    (j : Fin 3) (w : Env × Curve) (a z : Pt) (σ : Curve) : Prop where
  ra : Ready Φ N₀ B₀ a
  rz : Ready Φ N₀ B₀ z
  aa : Act j a
  az : Act j z
  ea : a.env Φ = w.1
  ez : z.env Φ = w.1
  ey : a.x = z.x ∧ a.y = z.y
  oa : Over Φ a.y a.u w.2
  oz : Over Φ z.y z.u w.2
  na : Ended Φ N₀ B₀ a w.2
  nz : Ended Φ N₀ B₀ z w.2
  pa : a.m.Prefix w.2
  pz : z.m.Prefix w.2
  fo : FirstOf Φ a
  so : StrokeOr Φ z σ
  fi : Firm z.d σ
  la : (j = 0 ∧ z.μ = .fresh ∧ Stroke Φ z σ ∧ (z.m.join σ).Prefix w.2) ∨ (j ≠ 0 ∧ LastOf Φ z σ w.2)
  m0 : ∀ t, ∃ K, M t (w.1, r.ini (see w.1)) = ob Φ.k δ (C j a) (!t) K ∧ Rk Φ.k δ (C j a) (Curve.const a.d.launch) (!t) K
  m1 : ∀ t, ∃ K, M t w = ob Φ.k δ (C j z) (!t) K ∧ Rk Φ.k δ (C j z) σ (!t) K

namespace Pick
variable [Tall] {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {C : Fin 3 → Pt → Comparison 1} {T : Fin 4 → Pt → Measure Curve}
  {Rf : Kernel (Ref × Curve) Curve} {r : Rule Ref} {b : Back r} {St : Kernel (Env × Curve) Curve} {E : Set Env}
  {V : Set (Env × Curve)} {Gs : Set ((Env × Curve) × Curve)} {S : Env × Curve → Pt} {n₀ : ℕ} {F : Set (Ref × Curve)}
  {I : Env → Pt} {γ : Fin 3 → (Env × Curve) × Curve → ℝ} {G : Set ((Env × Curve) × Curve)}
  (h : Pick Φ N₀ B₀ N B δ H C T Rf r b St E V Gs S n₀ F I γ G)
include h

/-- **The records of a good arc.** -/
theorem desc {w : Env × Curve} (hE : w.1 ∈ E) (hg : w ∈ Good r b see V G n₀ F) {j : Fin 3} (hj : j = 0 → Boxed Φ.i Φ.a Φ.u) :
    ∃ a z σ, Desc Φ N₀ B₀ δ C r (muOf Φ δ C r b V S I γ j) j w a z σ := by
  obtain ⟨⟨-, hF⟩, hn⟩ := hg
  have hn := hn _ rfl
  cases hc : b.cnt (see w.1, w.2) with
  | zero =>
    rw [hc] at hn
    have e : w.2 = r.ini (see w.1) := hn
    rw [e] at hF
    obtain ⟨rd, hi, he, hm, ho⟩ := h.idle w.1 hE hF
    have hj0 : j ≠ 0 := fun h0 => (rd.idle hi).1 (hj h0)
    have hw : w = (w.1, r.ini (see w.1)) := Prod.ext rfl e
    have m0 : ∀ t, ∃ K, muOf Φ δ C r b V S I γ j t (w.1, r.ini (see w.1)) = ob Φ.k δ (C j (I w.1)) (!t) K ∧
        Rk Φ.k δ (C j (I w.1)) (Curve.const (I w.1).d.launch) (!t) K := fun t => by
      rw [h.mu_idle hE hF hj0]
      exact h.rk_bef rd (act_ne hj0 _) t
    have hu : (I w.1).u = w.1.2 := congrArg Prod.snd he
    have o : Over Φ (I w.1).y (I w.1).u w.2 := by rw [hu, e, ← hm]; exact ho
    have p : (I w.1).m.Prefix w.2 := by rw [hm, e]; exact N10_6.prefix_refl _
    have n : Ended Φ N₀ B₀ (I w.1) w.2 := ⟨I w.1, _, rd, rfl, rfl, rfl, Or.inr ⟨hi, rfl, by rw [hm, e]⟩⟩
    exact ⟨I w.1, I w.1, Curve.const (I w.1).d.launch, rd, rd, act_ne hj0 _, act_ne hj0 _, he, he, ⟨rfl, rfl⟩, o, o, n, n, p, p,
      Or.inr ⟨(rd.idle hi).1, (rd.idle hi).2.2.1⟩, Or.inr rfl, firm_const _, Or.inr ⟨hj0, Or.inr ⟨hi, rfl, by rw [hm, e]⟩⟩, m0, by rw [hw]; exact m0⟩
  | succ n =>
    rw [hc] at hn
    obtain ⟨f1, f2, f3, f4⟩ := h.fst_spec n w hn
    obtain ⟨g1, g2, g3, g4, g5⟩ := h.fol hn
    have hl : (lst r b see w).1 ∈ V := hn.2.2.1
    rw [f1] at f2
    have ra := h.rdy f2
    obtain ⟨-, -, -, i1, e1, p1⟩ := h.set.chn.ready _ f2
    obtain ⟨-, -, -, -, e2, -⟩ := h.set.chn.ready _ hl
    have xy := h.set.chn.same _ f2 _ hl rfl
    have u1 : (S (w.1, r.ini (see w.1))).u = w.1.2 := congrArg Prod.snd e1
    have u2 : (S (lst r b see w).1).u = w.1.2 := congrArg Prod.snd e2
    have oz : Over Φ (S (lst r b see w).1).y w.1.2 w.2 := by
      have := h.set.chn.ends _ hl _ g4
      have en : r.nx ((see (lst r b see w).1.1, (lst r b see w).1.2), (lst r b see w).2) = w.2 := hn.2.2.2.2.1
      rw [en] at this
      exact this hF
    have oa : Over Φ (S (w.1, r.ini (see w.1))).y (S (w.1, r.ini (see w.1))).u w.2 := by rw [xy.2, u1]; exact oz
    have pa : (S (w.1, r.ini (see w.1))).m.Prefix w.2 := by rw [p1]; exact h.ini_pre _ _ hn
    have fo : FirstOf Φ (S (w.1, r.ini (see w.1))) := by
      obtain ⟨c1, c2⟩ := h.set.chn.ini _ _ f2
      by_cases hB : Boxed Φ.i Φ.a Φ.u
      · exact Or.inl (c1.2 ⟨hB, rfl⟩)
      · refine Or.inr ⟨hB, ?_⟩
        rw [p1]
        exact (c2 hB).2
    have last : LastOf Φ (S (lst r b see w).1) (lst r b see w).2 w.2 := Or.inl ⟨g4, g2, g5⟩
    have nz : Ended Φ N₀ B₀ (S (lst r b see w).1) w.2 := ⟨_, _, g1, rfl, rfl, rfl, last⟩
    have na : Ended Φ N₀ B₀ (S (w.1, r.ini (see w.1))) w.2 := ⟨_, _, g1, xy.1.symm, xy.2.symm, u2.trans u1.symm, last⟩
    by_cases hj0 : j = 0
    · subst hj0
      have hB := hj rfl
      have fr : (S (w.1, r.ini (see w.1))).μ = .fresh := (h.set.chn.ini _ _ f2).1.2 ⟨hB, rfl⟩
      have us : (w.1, r.ini (see w.1)) ∈ Setup.used Φ r 0 := fun _ => ⟨hB, rfl⟩
      have st : Stroke Φ (S (w.1, r.ini (see w.1))) (fst r b n w).2 := by
        have := (h.stk f3).2
        rwa [f1] at this
      have fl := h.set.chn.follow _ f2 _ st
      refine ⟨_, _, (fst r b n w).2, ra, ra, fun _ => fr, fun _ => fr, e1, e1, ⟨rfl, rfl⟩, oa, oa, na, na, pa, pa, fo, Or.inl st,
        h.set.chn.firm _ f2 _ st,
        Or.inl ⟨rfl, fr, st, StrongMarkov.prefix_trans (fl.joined ra i1 st) f4⟩, fun t => ?_, fun t => ?_⟩
      · rw [h.mu_first f2 us]
        exact h.rk_bef ra (fun _ => fr) t
      · rw [h.mu_zero hn hB]
        have := h.rk_aft f3 (j := 0) (fun _ => ⟨hB, by rw [f1]⟩) t
        rwa [f1] at this
    · refine ⟨_, _, (lst r b see w).2, ra, g1, act_ne hj0 _, act_ne hj0 _, e1, e2, xy, oa, by rw [u2]; exact oz, na, nz, pa, g5.pre g1 g2 g4, fo, Or.inl g4, h.set.chn.firm _ hl _ g4,
        Or.inr ⟨hj0, last⟩, fun t => ?_, fun t => ?_⟩
      · rw [h.mu_first f2 (used_ne hj0 _)]
        exact h.rk_bef ra (act_ne hj0 _) t
      · rw [h.mu_after hn hj0]
        exact h.rk_aft hn.2.2.2.1 (used_ne hj0 _) t

/-- **The lower bound.** -/
theorem low {c : ℝ} (hc : PairAt Φ.k δ B N c) (c1 : c ≤ 1) {w : Env × Curve} (hE : w.1 ∈ E) (hg : w ∈ Good r b see V G n₀ F) (j : Fin 3) (t t' : Bool) :
    c ≤ af (muOf Φ δ C r b V S I γ j t (w.1, r.ini (see w.1))) (muOf Φ δ C r b V S I γ j t' w) := by
  by_cases hj : j = 0 → Boxed Φ.i Φ.a Φ.u
  · obtain ⟨a, z, σ, d⟩ := h.desc hE hg hj
    obtain ⟨K, e, hK⟩ := d.m0 t
    obtain ⟨K', e', hK'⟩ := d.m1 t'
    have hk : key Φ a = key Φ z := by
      have u1 : a.u = z.u := congrArg Prod.snd (d.ea.trans d.ez.symm)
      unfold key
      rw [d.ey.1, d.ey.2, u1]
    rw [e, e']
    exact (low_rk h.set.cap hc d.ra d.rz hk d.aa d.az hK hK').2
  · push Not at hj
    obtain ⟨rfl, hB⟩ := hj
    rw [mu_none hB, mu_none hB, N11_1FinAff.af_self]
    exact c1

/-- **Arcs which match have close laws at the first and at the last state.** -/
theorem close {R r₀ η : ℝ} (h0 : 0 < r₀) (hr : Rad Φ H r₀) (hη : 0 < η) (hn : NearAt Φ.k δ B N r₀ η) (hm : Matched Φ N₀ B₀ H R r₀) {v v' : View} {u : Curve × Curve} {m m' : Curve}
    (hE : (v, u) ∈ E) (hE' : (v', u) ∈ E) (hg : ((v, u), m) ∈ Good r b see V G n₀ F) (hg' : ((v', u), m') ∈ Good r b see V G n₀ F) (hv : v.2 = v'.2)
    (hM : Φ.Match R v.1 v'.1 (u.1.join m) (u.1.join m')) (j : Fin 3) (t : Bool) :
    1 - η ≤ af (muOf Φ δ C r b V S I γ j t ((v, u), r.ini (see (v, u)))) (muOf Φ δ C r b V S I γ j t ((v', u), r.ini (see (v', u)))) ∧
      1 - η ≤ af (muOf Φ δ C r b V S I γ j t ((v, u), m)) (muOf Φ δ C r b V S I γ j t ((v', u), m')) := by
  by_cases hj : j = 0 → Boxed Φ.i Φ.a Φ.u
  · obtain ⟨a, z, σ, d⟩ := h.desc hE hg hj
    obtain ⟨a', z', σ', d'⟩ := h.desc hE' hg' hj
    have key : ∀ x x' : Pt, Ready Φ N₀ B₀ x → Ready Φ N₀ B₀ x' → x.env Φ = (v, u) → x'.env Φ = (v', u) → Over Φ x.y x.u m → Over Φ x'.y x'.u m' →
        Ended Φ N₀ B₀ x m → Ended Φ N₀ B₀ x' m' → x.m.Prefix m → x'.m.Prefix m' → _ := fun x x' r r' e e' o o' n n' p p' => hm x x' m m' r r' o o' n n' p p'
      ((congrArg Prod.snd e).trans (congrArg Prod.snd e').symm)
      (by rw [show Φ.view x.x x.y = v from congrArg Prod.fst e, show Φ.view x'.x x'.y = v' from congrArg Prod.fst e']; exact hv)
      (by rw [show Φ.view x.x x.y = v from congrArg Prod.fst e, show Φ.view x'.x x'.y = v' from congrArg Prod.fst e', show x.u = u from congrArg Prod.snd e]
          exact hM)
    obtain ⟨k1, k2, -, -⟩ := key a a' d.ra d'.ra d.ea d'.ea d.oa d'.oa d.na d'.na d.pa d'.pa
    obtain ⟨l1, -, l3, l4⟩ := key z z' d.rz d'.rz d.ez d'.ez d.oz d'.oz d.nz d'.nz d.pz d'.pz
    refine ⟨?_, ?_⟩
    · obtain ⟨K, e, hK⟩ := d.m0 t
      obtain ⟨K', e', hK'⟩ := d'.m0 t
      rw [show muOf Φ δ C r b V S I γ j t ((v, u), r.ini (see (v, u))) = _ from e, show muOf Φ δ C r b V S I γ j t ((v', u), r.ini (see (v', u))) = _ from e']
      exact close_rk h.set.cap h0 hr hn d.ra d'.ra k1 d.aa d'.aa (Or.inr rfl) (Or.inr rfl) (firm_const _) (firm_const _) (k2 d.fo d'.fo j d.aa d'.aa) hK hK'
    · obtain ⟨K, e, hK⟩ := d.m1 t
      obtain ⟨K', e', hK'⟩ := d'.m1 t
      rw [e, e']
      refine close_rk h.set.cap h0 hr hn d.rz d'.rz l1 d.az d'.az d.so d'.so d.fi d'.fi ?_ hK hK'
      rcases d.la with ⟨j0, f, s, p⟩ | ⟨j0, s⟩
      · rcases d'.la with ⟨-, f', s', p'⟩ | ⟨j0', -⟩
        · subst j0
          exact l3 f f' σ σ' s s' p p'
        · exact absurd j0 j0'
      · rcases d'.la with ⟨j0', -⟩ | ⟨-, s'⟩
        · exact absurd j0' j0
        · exact l4 σ σ' s s' j j0
  · push Not at hj
    obtain ⟨rfl, hB⟩ := hj
    rw [mu_none hB, mu_none hB, mu_none hB, mu_none hB, N11_1FinAff.af_self]
    exact ⟨by linarith, by linarith⟩

end Pick

end IGBlueprint.Lib.N11_4Sdm
