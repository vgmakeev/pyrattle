# GitHub metadata

## About

Rattle-style formal verification for Python with AnTT. Check contracts, loops and API call order with JSON diagnostics for developers and AI agents.

## Topics

`rattle` `anthropic-rattle` `antt` `formal-verification` `python` `pydantic` `ai-agents` `static-analysis` `design-by-contract` `ty` `ruff` `uv`

## Release summary

PyRattle uses AnTT, the proof checker behind Anthropic’s Rattle, to verify contracts on a restricted subset of typed Python before deployment. Version 0.1.3 checks symbolic collection keys, nested records, two-variant results and cleanup after explicit exceptions, assuming adapters honor their contracts. The example suite covers 130 functions across 47 modules, with replayable proofs for the emitted intermediate representation and JSON diagnostics for developers and AI agents.
