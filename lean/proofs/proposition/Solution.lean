-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoDomPathDiameterRefutation

open D5.S0.Certificates
open D5.S3.ConceptDynamics.GraphColoring

private theorem kokEndpointTable_eq (i : ℕ) :
    KokDomPath.endpointTable i = JacoExponentialDominationRefutation.endpointTable i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [KokDomPath.endpointTable, JacoExponentialDominationRefutation.endpointTable,
      JacoExponentialDominationRefutation.extendEndpoints, ih]

private theorem kokJaco_eq (n : ℕ) :
    KokDomPath.jaco n = JacoDomPathDiameterRefutation.jaco n := by
  ext a b
  simp only [KokDomPath.jaco, JacoDomPathDiameterRefutation.jaco,
    JacoExponentialDominationRefutation.Adj, KokDomPath.rightEndpoint,
    JacoExponentialDominationRefutation.jacoRight, kokEndpointTable_eq]

private theorem kokMinimumToUpstream {V : Type} [Fintype V]
    (G : SimpleGraph V) (D : Finset V) (h : KokDomPath.IsMinimumDominating G D) :
    G.IsNDominatingSet G.dominationNumber D := by
  obtain ⟨E, hE⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber G
  refine ⟨h.1, le_antisymm ?_ (SimpleGraph.dominationNumber_le_of_isDominating G D h.1)⟩
  exact hE.card_eq ▸ h.2 E hE.isDominating

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply JacoDomPathDiameterRefutation.result
  intro n hn
  let hasShortDomPath (G : SimpleGraph (KokDomPath.Vertex n)) : Prop :=
    ∃ w : G.Walk ⟨1, by simp [hn]⟩ ⟨n, by simp [hn]⟩,
      (w.IsPath ∧ ∃ D : Finset (KokDomPath.Vertex n), D ⊆ w.support.toFinset ∧
        KokDomPath.IsMinimumDominating (SimpleGraph.pathGraph (w.length + 1))
          (Finset.univ.filter fun i => w.getVert i ∈ D) ∧
        KokDomPath.IsMinimumDominating G D) ∧ w.length ≤ G.diam + 1
  have hShort : hasShortDomPath (KokDomPath.jaco n) := h n hn
  rw [kokJaco_eq] at hShort
  obtain ⟨w, ⟨hw, D, hD, hPath, hGraph⟩, hLength⟩ := hShort
  exact ⟨w, ⟨hw, D, hD, kokMinimumToUpstream _ _ hPath,
    kokMinimumToUpstream _ _ hGraph⟩, hLength⟩
