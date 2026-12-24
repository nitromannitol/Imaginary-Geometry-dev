import IGBlueprint.Lib.N11_4SqePth
import IGBlueprint.Lib.N63_6FinSeg

/-! # Node 11.4, the strokes: the stop at an arc of an antichain

`Anti Q`: no curve has two beginnings in `Q`. `stopOf Q`: the stop at the beginning in `Q`. `Kq P Q`: the records with picture in `Q`.
`path_to`, `path_from`: a typical path `c` of the partition `P` has a beginning with picture `σ ∈ Q` off the gates exactly if it is confined for the
stop at the records with picture in `Q`, and then `σ` is the picture of the record. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinFin (upTo upTo_cont upTo_congr map_upTo map_path trace_upTo prefix_iff clock_exists Par exists_par leg through_spec scale_mem')
open IGBlueprint.Lib.N11_1FinSta (core_cont core_inj core_maps core_zero closure_common common_rel wall_closed core_half)
open IGBlueprint.Lib.N11_1FinHit (Reg)
open IGBlueprint.Lib.N11_3Fin (ends_upTo simple_upTo simple_ofFun phys_cont ends_ofFun)
open IGBlueprint.Lib.N11_4Gate (inner_closed map_injOn)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N11_1Rep (into_back trace_core)

local notation "I" => unitInterval

/-- No curve has two beginnings in `Q`. -/
def Anti (Q : Set Curve) : Prop := ∀ x ∈ Q, ∀ y ∈ Q, x.Prefix y → x = y

theorem prefix_total {x y d : Curve} (h : x.Prefix d) (h' : y.Prefix d) : x.Prefix y ∨ y.Prefix x := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨t', ht', e'⟩ := h'
  rcases le_total t t' with hl | hl
  · left; rw [← e, ← e']; exact N63_6Fin.part_part' d ht' ht hl
  · right; rw [← e, ← e']; exact N63_6Fin.part_part' d ht ht' hl

theorem Anti.eq {Q : Set Curve} (h : Anti Q) {x y d : Curve} (hx : x ∈ Q) (hy : y ∈ Q) (h1 : x.Prefix d) (h2 : y.Prefix d) : x = y := by
  rcases prefix_total h1 h2 with h3 | h3
  exacts [h x hx y hy h3, (h y hy x hx h3).symm]

/-- The stop at the beginning in `Q`. -/
def stopOf (Q : Set Curve) : PrefixStop where
  hits := {c | ∃ x ∈ Q, x.Prefix c}
  cut c := if h : ∃ x ∈ Q, x.Prefix c then h.choose else c

theorem cut_spec {Q : Set Curve} {c : Curve} (h : c ∈ (stopOf Q).hits) : (stopOf Q).cut c ∈ Q ∧ ((stopOf Q).cut c).Prefix c := by
  have h' : ∃ x ∈ Q, x.Prefix c := h
  have e : (stopOf Q).cut c = h'.choose := dite_eq_left h'
  rw [e]; exact h'.choose_spec

theorem cut_eq {Q : Set Curve} (h : Anti Q) {x c : Curve} (hx : x ∈ Q) (hp : x.Prefix c) : (stopOf Q).cut c = x :=
  have := cut_spec (show c ∈ (stopOf Q).hits from ⟨x, hx, hp⟩)
  h.eq this.1 hx this.2 hp

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {Q : Set Curve}

/-- The records with picture in `Q`. -/
def Kq (P : Partition n) (Q : Set Curve) : Set Curve := {e | e ∈ N11_4Gate.Inner ∧ P.physical e ∈ Q}

/-- The core carries an inner curve to an inner curve. -/
theorem inner_core (h : P.valid N B δ) {e : Curve} (he : e ∈ N11_4Gate.Inner) : e.map P.core ∈ N11_4Gate.Inner := by
  have hs := inner_closed he
  have hc := core_cont h
  have hc' := hc.mono hs
  refine ⟨N7_3Base.curve_simple_map he.1 isClosed_closure.isCompact hc hs (core_inj h), ?_, fun z => ?_⟩
  · rw [N7_3Base.curve_start_map isClosed_closure.isCompact hc hs, he.2.1, core_zero h]
  rw [trace_core h hs]
  rintro _ ⟨p, hp, rfl⟩
  -- the point `z` comes from at most one point
  obtain ⟨z', hz'⟩ : ∃ z', ∀ q ∈ e.trace, P.core q = z → q = z' := by
    by_cases h1 : ∃ q ∈ e.trace, P.core q = z
    · obtain ⟨q, hq, e1⟩ := h1
      exact ⟨q, fun q' hq' e2 => core_inj h (hs hq') (hs hq) (e2.trans e1.symm)⟩
    · exact ⟨z, fun q hq e1 => absurd ⟨q, hq, e1⟩ h1⟩
  have h2 := ((hc' p hp).mono (sdiff_subset.trans inter_subset_left)).mem_closure_image (he.2.2 z' hp)
  refine closure_mono ?_ h2
  rintro _ ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩
  exact ⟨⟨mem_image_of_mem _ hq1, (core_half h hq2).1⟩, fun e1 => hq3 (hz' q hq1 e1)⟩

theorem phys_eq (h : P.valid N B δ) {e : Curve} (he : e.trace ⊆ closure half) : (e.map P.core).map P.d.f = P.physical e :=
  N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact he (core_cont h) (core_maps h) h.1.2.1.2

/-- An inner record is known from its picture. -/
theorem phys_inj (h : P.valid N B δ) : InjOn P.physical N11_4Gate.Inner := fun e he e' he' hh => by
  have h1 := inner_closed he
  have h2 := inner_closed he'
  have a1 := inner_core h he
  have a2 := inner_core h he'
  rw [← phys_eq h h1, ← phys_eq h h2] at hh
  have h3 : e.map P.core = e'.map P.core := map_injOn h.1 a1 a2 (by
    rw [mapOnTrace_apply (inner_closed a1), mapOnTrace_apply (inner_closed a2)]; exact hh)
  rw [← into_back h h1, h3, into_back h h2]

theorem kq_anti (h : P.valid N B δ) (hQ : Anti Q) : Anti (Kq P Q) := fun _ hx _ hy hp =>
  phys_inj h hx.1 hy.1 (hQ _ hx.2 _ hy.2 (N11_1Rep.prefix_map hp ((phys_cont h).mono (inner_closed hy.1))))

/-- **From the arc to the record.** -/
theorem path_to (h : P.valid N B δ) (hQ : Anti Q) {a : Stage} (ha : Reg a) (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) {σ : Curve}
    (hσ : σ ∈ Q) (hs : σ.Simple) (hd : Disjoint σ.trace (⋃ i, P.place i '' withRails)) (hp : σ.Prefix (a.path.map P.d.f)) :
    P.confined (stopOf (Kq P Q)) a.path ∧ P.read (stopOf (Kq P Q)) a.path ∈ Kq P Q ∧ P.physical (P.read (stopOf (Kq P Q)) a.path) = σ := by
  obtain ⟨γ, ρ, ς, p⟩ := exists_par ha.gen ha.pos
  have T := typ_of ha hi p
  have L := leg h p ha.gen hi
  have K : IsCompact (closure (half : Set Sph)) := isClosed_closure.isCompact
  have hfc : ContinuousOn P.d.f (closure half) := h.1.2.1.2
  have hfi : InjOn P.d.f half := h.1.2.1.1.2.2.1.injOn
  have hγ := p.cont
  have hfγ : ContinuousOn (P.d.f ∘ γ) I := hfc.comp hγ p.shut
  have hmp : a.path.map P.d.f = Curve.ofFun (P.d.f ∘ γ) := by
    rw [p.path]; exact map_path hγ (hfc.mono (by rintro _ ⟨v, hv, rfl⟩; exact p.shut v hv))
  rw [hmp] at hp
  obtain ⟨τ, hτ, rfl⟩ := (prefix_iff hfγ).1 hp
  have hsub : Icc 0 τ ⊆ I := Icc_subset_Icc_right hτ.2
  have h0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun e => ?_
    have h1 := ends_upTo hτ.1 (hfγ.mono hsub)
    have h2 : (upTo (P.d.f ∘ γ) τ).run 1 = (upTo (P.d.f ∘ γ) τ).run 0 := h1.2.trans ((congrArg _ e.symm).trans h1.1.symm)
    exact one_ne_zero (hs ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h2)
  have hinj := T.inj_of hfc hfi h0 hτ.2 hs
  rw [trace_upTo hτ.1 (hfγ.mono hsub)] at hd
  have hnE : ∀ v ∈ Icc 0 τ, γ v ∉ P.excluded := fun v hv h1 => by
    obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 h1
    refine disjoint_left.1 hd (mem_image_of_mem _ hv) (mem_iUnion.2 ⟨i, z, hz, ?_⟩)
    show P.d.f (P.gate i z) = P.d.f (γ v); rw [e]
  have hnW : ∀ v ∈ Icc 0 τ, γ v ∉ P.wall := fun v hv h1 => hnE v hv (N11_1FinFin.wall_sub h h1)
  obtain ⟨u, t1, t2, t3, t4, t5⟩ := L.first K
  have hτu : τ ≤ u := by
    by_contra h1
    exact hnW u ⟨t1.1, (not_le.1 h1).le⟩ (t3 ((not_le.1 h1).trans_le hτ.2))
  have hcy : ContinuousOn (P.into ∘ γ) (Icc 0 u) := L.pull K t1.2 t4
  have hsp : ∀ v ∈ Icc 0 u, P.into (γ v) ∈ closure half ∧ P.core (P.into (γ v)) = γ v := fun v hv => N14_1.inverseOn_spec (t4 v hv)
  have hy5 : ((Curve.ofFun γ).through P.wall).map P.into = upTo (P.into ∘ γ) u := t5
  have hτu' : Icc 0 τ ⊆ Icc 0 u := Icc_subset_Icc_right hτu
  have hcyτ := hcy.mono hτu'
  have hz : (pt 0 : Sph) ∈ closure half := T.start ▸ p.shut 0 ⟨le_rfl, zero_le_one⟩
  have hin : upTo (P.into ∘ γ) τ ∈ N11_4Gate.Inner := by
    refine T.inner h0 hτ.2 hinj hcyτ ?_ ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ e
      rw [← (hsp v (hτu' hv)).2, ← (hsp w (hτu' hw)).2, e]
    · have h1 := hsp 0 ⟨le_rfl, t1.1⟩
      rw [T.start] at h1
      exact core_inj h h1.1 hz (h1.2.trans (core_zero h).symm)
    · intro v hv hh
      have hv' := Ioo_subset_Icc_self hv
      have h1 := common_rel h (by rw [closure_common h]; exact t4 v (hτu' hv')) hh (hnW v hv')
      obtain ⟨q, hq, e⟩ := h1
      have h2 := hsp v (hτu' hv')
      rw [core_inj h h2.1 (subset_closure hq) (h2.2.trans e.symm)]; exact hq
  have htr := inner_closed hin
  have hph : P.physical (upTo (P.into ∘ γ) τ) = upTo (P.d.f ∘ γ) τ := by
    unfold Partition.physical
    rw [map_upTo hτ.1 hcyτ ((phys_cont h).mono (by rintro _ ⟨v, hv, rfl⟩; exact (hsp v (hτu' hv)).1))]
    refine upTo_congr hτ.1 fun v hv => ?_
    show P.d.f (P.core (P.into (γ v))) = P.d.f (γ v)
    rw [(hsp v (hτu' hv)).2]
  have hKq : upTo (P.into ∘ γ) τ ∈ Kq P Q := ⟨hin, by rw [hph]; exact hσ⟩
  have hpre : (upTo (P.into ∘ γ) τ).Prefix (upTo (P.into ∘ γ) u) := by
    rcases t1.1.eq_or_lt with e | hu
    · exact absurd (h0.trans_le hτu) (e ▸ lt_irrefl _)
    refine (prefix_iff (upTo_cont hu.le hcy)).2 ⟨τ / u, ⟨div_nonneg hτ.1 hu.le, (div_le_one hu).2 hτu⟩, ?_⟩
    refine N5_2.ofFun_congr fun x _ => ?_
    show (P.into ∘ γ) (τ * x) = (P.into ∘ γ) (u * (τ / u * x))
    rw [← mul_assoc, mul_div_cancel₀ _ hu.ne']
  have hr : P.read (stopOf (Kq P Q)) a.path = upTo (P.into ∘ γ) τ := by
    unfold Partition.read
    simp only
    rw [p.path, hy5, ite_eq_left (show _ ∈ (stopOf (Kq P Q)).hits from ⟨_, hKq, hpre⟩)]
    exact cut_eq (kq_anti h hQ) hKq hpre
  have hco : (upTo (P.into ∘ γ) τ).map P.core = upTo γ τ := L.push K hτ.1 hτ.2 fun v hv => t4 v (hτu' hv)
  rw [hr]
  refine ⟨?_, hKq, hph⟩
  show ((P.read _ a.path).map P.core).Prefix a.path ∧ Disjoint ((P.read _ a.path).map P.core).trace P.excluded
  rw [hr, hco, trace_upTo hτ.1 (hγ.mono hsub), p.path]
  refine ⟨(prefix_iff hγ).2 ⟨τ, hτ, rfl⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨v, hv, rfl⟩; exact hnE v hv

/-- **From the record to the arc.** -/
theorem path_from (h : P.valid N B δ) {S : PrefixStop} {c : Curve} (hc : c.trace ⊆ closure half) (h1 : P.confined S c) (h2 : P.read S c ∈ Kq P Q) :
    P.physical (P.read S c) ∈ Q ∧ (P.physical (P.read S c)).Prefix (c.map P.d.f) := by
  refine ⟨h2.2, ?_⟩
  rw [← phys_eq h (inner_closed h2.1)]
  exact N11_1Rep.prefix_map h1.1 (h.1.2.1.2.mono hc)

end IGBlueprint.Lib.N11_4Sqe
