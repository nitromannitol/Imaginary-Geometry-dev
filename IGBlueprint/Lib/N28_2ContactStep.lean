import IGBlueprint.Lib.N28_2ContactRead
import IGBlueprint.Lib.N28_2ContactSplice
import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.N28_2RowsTypical
import IGBlueprint.Lib.N28_2BaseClear
import IGBlueprint.Lib.N28_2HeightOfBase
import IGBlueprint.Lib.N34_4TestDefs
import IGBlueprint.Lib.N34_4ContDefs

/-! Node 28.2: the contact step from the physical tests and the physical atlas of node 34.4, the
reading of the marked strand under one fixed policy, and the push forward of a small helper cap. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint.Lib.N27_3
open IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

theorem contact_step_of {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q)
    {F : Frame} (hv : F.valid p) {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    (htests : ∀ {G : Readers44}, Right44 p.q G → ∀ {D : Policy44}, Borel44 D → Cont44 D →
      ChartTypical p.q (gateRead44 p.q D G))
    (hatlas : ∃ D, Atlas44 p.q D ∧ Cont44 D)
    (hmarked : ∀ {D : Policy44}, Borel44 D → Cont44 D → ∀ {G : Readers44}, Right44 p.q G →
      ∀ᵐ x ∂entrance p, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
        let t := τ x.1
        let A := strand p x i (F.m 0)
        let B := strand p x i (F.m 1)
        ∀ c u d S : ℝ,
          Before x.1 c u t → x.1.intervalRule t → u < d → d < t → t < S →
          InjOn x.1.η (Icc t S) →
          (∀ v ∈ Ioc t S, x.1.η v ∈ x.1.η '' Icc u t → x.1.η v ∈ x.1.η '' Ioo u d) →
          ∀ a b s w : ℝ, a ∈ Ioo c u → b ∈ Ioo d t → s ∈ Ico t S →
          MapsTo x.1.η (Icc a d ∪ Icc b S) (points F.O) →
          (∀ v ∈ Icc a d, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 0)) →
          (∀ v ∈ Icc b S, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 1)) →
          ((s = t ∧ w = u) ∨ (t < s ∧ w ∈ Ioo u d ∧ A.pos w = B.pos s)) →
          ∃ r > 0, ∀ e : Side, ∀ R : RecordCap,
            planeSlot28 D F.O x.1 e A B a u d b t w s S r R →
            G e p.ρ (pullAdd (hCap 2) R.chart.f
              (fun z => -B.offset - chi p.q * R.arg z) (F.l.field F.O p x.2.rep)) = R.segment B)
    (hpushed : ∀ᵐ x ∂entrance p, ∀ y, F.Regular p y →
      ∀ (K : ContactData F p x y (τ x.1)) (f : Fld F.V) (P : HelperPacket K f),
        P.e.sign * P.g.height p.q = p.r →
        ∀ u > P.s, ∀ v > P.t', P.a.gateArc u → P.b.gateArc v →
        ∀ r > 0, ∃ r' > 0, ∀ R M Q q, capData P.C P.e P.a P.b P.s P.t' u v r' R M Q q →
          ∃ R' κ, Pushed P u r R M Q q R' κ) :
    F.Works p fun x _ y => F.Contact p x y (τ x.1) := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  -- one policy and one reader, before every null set
  obtain ⟨D, ⟨hDb, hDc⟩, hDk⟩ := hatlas
  obtain ⟨G, hG⟩ := choose44 hf
  obtain ⟨W, hW, hbase⟩ := base_clear hp hk hc hv hτ
  have hpk := helper_packets hf hv hW (chartTypical_inter (htests hG hDb hDk) hDc)
  have hQ : IsMarkovKernel F.Q := hv.2.2.2.2.2.2.2.1
  have : IsProbabilityMeasure (diskLaw0 F.V) :=
    N25_2.isProbabilityMeasure_gffLaw (N27_5.disk_facts hv.1).2.1 (m := fun _ => 0)
      locallyIntegrableOn_zero
  have hall := hpk.and (regular_rows hv)
  have hall' := Measure.ae_ae_of_ae_compProd (μ := diskLaw0 F.V) (κ := F.Q) hall
  refine works_of (((plane_reg hp hk).and (hmarked hDb hDk hG)).and
    ((hbase.and (height_of_base (τ := τ) hp hk hv)).and
      (hpushed.and (splice (F := F) (τ := τ) hp hk)))) ?_
  filter_upwards [hall'] with f hf'
  rintro x ⟨⟨hx, hmark⟩, ⟨hbx, hhx⟩, hpx, hsx⟩ hnear
  filter_upwards [hf'] with y hy
  obtain ⟨hpacket, hreg⟩ := hy
  intro i hal c u d S hbef hrule hud hdt htS hinj hret b₀ hb₀ b₁ hb₁ a b s f₀ f₁ ha hb hs hO hm₀ hm₁
    r₀ r₁ e₀ e₁ e hor
  obtain ⟨i₀, hi₀, rfl⟩ := hb₀
  obtain ⟨i₁, hi₁, rfl⟩ := hb₁
  obtain ⟨w, hw⟩ : ∃ w, (s = τ x.1 ∧ w = u) ∨ (τ x.1 < s ∧ w ∈ Ioo u d ∧
      (strand p x i (F.m 0)).pos w = (strand p x i (F.m 1)).pos s) := by
    rcases hs.1.eq_or_lt with h | h
    · exact ⟨u, Or.inl ⟨h.symm, rfl⟩⟩
    · rcases hor with h' | ⟨w, hw, hw'⟩
      · exact absurd h' h.ne'
      · refine ⟨w, Or.inr ⟨h, hw, ?_⟩⟩
        rw [(hx.strand i (F.m 0)).2.1, (hx.strand i (F.m 1)).2.1]
        exact hw'
  let K : ContactData F p x y (τ x.1) :=
    { i := i, c := c, u := u, d := d, S := S, a := a, b := b, s := s, w := w, f₀ := f₀, f₁ := f₁,
      i₀ := i₀, i₁ := i₁, aligned := hal, before := hbef, rule := hrule, hud := hud, hdt := hdt,
      htS := htS, inj := hinj, returns := hret, h₀ := hi₀, h₁ := hi₁, ha := ha, hb := hb, hs := hs,
      inO := hO, mark₀ := hm₀, mark₁ := hm₁, ride₀ := r₀, ride₁ := r₁, far₀ := e₀, far₁ := e₁,
      far := e, hw := hw }
  -- the packet at the base
  obtain ⟨j, l, r, m, n, T, hclear, hbT, hTr, hwr, htn, hsn, hfirst⟩ := hbx y hreg K
  obtain ⟨g, H', C, o, φ, ψ, l', m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    hpacket j i₀ i₁ hi₀ hi₁ l r m n T _ _ hclear hbT hTr htn hfirst
  let P : HelperPacket K f :=
    { V := W j, g := g, H' := H', C := C, e := o, φ := φ, ψ := ψ, l := l', r := r, m := m', n := n,
      T := T, hV := (hW j).1, valid := h1, good := h3, field := h4, hl := h5.2, hT := hbT.2,
      hTr := hTr, hw := hwr, hm := h6.2, hn := hsn, fol₀ := h7, fol₁ := h8, ori := h9 }
  have hh := hhx y hreg K f P
  -- the reading of the helper and the reading of the true strand, with the same `D` and `G`
  obtain ⟨u', hu', v', hv', ρ₀, hρ₀, hua, hvb, hread⟩ := read_at hp hf hx P hh h2.1 h2.2
  obtain ⟨ρ₁, hρ₁, htrue⟩ := hmark i hal c u d S hbef hrule hud hdt htS hinj hret a b s w ha hb hs
    hO hm₀ hm₁ hw
  obtain ⟨ρ₂, hρ₂, hpush⟩ := hpx y hreg K f P hh u' hu' v' hv' hua hvb ρ₁ hρ₁
  obtain ⟨R, hslot, hR⟩ := hread (min ρ₀ ρ₂) (lt_min hρ₀ hρ₂) (min_le_left _ _)
  obtain ⟨M, Q, ν, q, hcap, hpol⟩ := slot44_iff.1 hslot
  have hcap' := hcap.mono (min_le_right ρ₀ ρ₂)
  obtain ⟨R', κ, hR'⟩ := hpush R M Q q hcap'
  have htrue' := htrue P.e R' (slot_push hR' D hpol)
  rw [push_field hv hnear hcap' hR', hR] at htrue'
  exact hsx y hreg K f P u' v' ρ₁ ρ₂ R M Q q R' κ hcap' hR' htrue'.symm

end IGBlueprint.Lib.N28_2
