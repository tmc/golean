package mcp

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
)

// MCP server identification and protocol metadata.
const (
	ProtocolVersion = "2025-03-26"
	ServerName      = "golean-mcp"
	ServerVersion   = "0.1.0-exp"
)

// Standard JSON-RPC 2.0 error codes.
const (
	CodeParseError     = -32700
	CodeInvalidRequest = -32600
	CodeMethodNotFound = -32601
	CodeInvalidParams  = -32602
	CodeInternalError  = -32603
)

// EvidenceKind classifies the epistemic provenance of every MCP tool response.
type EvidenceKind string

const (
	// EvidenceEditor marks advisory diagnostics from editor.Session.
	EvidenceEditor EvidenceKind = "editor"

	// EvidenceTacticProvisional marks interactive tactic states from exp/proofstate.
	EvidenceTacticProvisional EvidenceKind = "tactic_provisional"

	// EvidenceKernelVerified marks independent fresh replay and/or loadExts:=false
	// kernel checks under axioms.AxiomPolicy.
	EvidenceKernelVerified EvidenceKind = "kernel_verified"

	// EvidenceIndex marks structural declaration metadata from leanindex, search,
	// or synthesis.Export.
	EvidenceIndex EvidenceKind = "index"

	// EvidenceChallenge marks bounded refutation and paired-control results from
	// exp/challenge.
	EvidenceChallenge EvidenceKind = "challenge"
)

// Request is an incoming JSON-RPC 2.0 request or notification.
type Request struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method"`
	Params  json.RawMessage `json:"params,omitempty"`
}

// Response is an outgoing JSON-RPC 2.0 response.
type Response struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Result  any             `json:"result,omitempty"`
	Error   *RPCError       `json:"error,omitempty"`
}

// RPCError is a JSON-RPC 2.0 error object.
type RPCError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
	Data    any    `json:"data,omitempty"`
}

// InitializeParams carries MCP client initialization metadata.
type InitializeParams struct {
	ProtocolVersion string         `json:"protocolVersion,omitempty"`
	Capabilities    map[string]any `json:"capabilities,omitempty"`
	ClientInfo      map[string]any `json:"clientInfo,omitempty"`
}

// InitializeResult is returned in response to MCP initialize.
type InitializeResult struct {
	ProtocolVersion string             `json:"protocolVersion"`
	Capabilities    ServerCapabilities `json:"capabilities"`
	ServerInfo      ServerInfo         `json:"serverInfo"`
}

// ServerCapabilities declares MCP capabilities supported by this server.
type ServerCapabilities struct {
	Tools *ToolsCapability `json:"tools,omitempty"`
}

// ToolsCapability declares MCP tool support.
type ToolsCapability struct {
	ListChanged bool `json:"listChanged,omitempty"`
}

// ServerInfo identifies this MCP server.
type ServerInfo struct {
	Name    string `json:"name"`
	Version string `json:"version"`
}

// Tool describes one MCP tool exposed by tools/list.
type Tool struct {
	Name        string         `json:"name"`
	Description string         `json:"description"`
	InputSchema map[string]any `json:"inputSchema"`
}

// ToolsListResult is returned in response to MCP tools/list.
type ToolsListResult struct {
	Tools []Tool `json:"tools"`
}

// CallToolParams carries parameters for MCP tools/call.
type CallToolParams struct {
	Name      string          `json:"name"`
	Arguments json.RawMessage `json:"arguments,omitempty"`
}

// ContentBlock is one MCP content entry in a tool result.
type ContentBlock struct {
	Type string `json:"type"`
	Text string `json:"text"`
}

// CallToolResult is returned in response to MCP tools/call.
type CallToolResult struct {
	Content           []ContentBlock `json:"content"`
	StructuredContent any            `json:"structuredContent,omitempty"`
	IsError           bool           `json:"isError,omitempty"`
}

var errRequestTooLarge = errors.New("json-rpc request exceeds maximum line size")

// readLineLimited reads a single newline-delimited message up to maxBytes.
// If a line exceeds maxBytes, the remainder of that line is drained so the
// stream stays aligned and errRequestTooLarge is returned.
func readLineLimited(r *bufio.Reader, maxBytes int) ([]byte, error) {
	var buf []byte
	tooLarge := false
	for {
		chunk, err := r.ReadSlice('\n')
		if !tooLarge {
			if len(buf)+len(chunk) > maxBytes {
				tooLarge = true
				buf = nil
			} else {
				buf = append(buf, chunk...)
			}
		}
		if err == nil {
			if tooLarge {
				return nil, fmt.Errorf("%w (%d bytes)", errRequestTooLarge, maxBytes)
			}
			return bytes.TrimRight(buf, "\r\n"), nil
		}
		if errors.Is(err, bufio.ErrBufferFull) {
			continue
		}
		if errors.Is(err, io.EOF) {
			if tooLarge {
				return nil, fmt.Errorf("%w (%d bytes)", errRequestTooLarge, maxBytes)
			}
			if len(buf) == 0 {
				return nil, io.EOF
			}
			return bytes.TrimRight(buf, "\r\n"), nil
		}
		return nil, err
	}
}

func isNullOrEmptyID(id json.RawMessage) bool {
	trimmed := bytes.TrimSpace(id)
	return len(trimmed) == 0
}

func normalizeID(id json.RawMessage) json.RawMessage {
	trimmed := bytes.TrimSpace(id)
	if len(trimmed) == 0 {
		return json.RawMessage("null")
	}
	return trimmed
}

func decodeStrictJSON(raw json.RawMessage, dst any) error {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		return nil
	}
	dec := json.NewDecoder(bytes.NewReader(trimmed))
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		return fmt.Errorf("invalid arguments: %w", err)
	}
	if err := dec.Decode(new(any)); err != io.EOF {
		return fmt.Errorf("invalid arguments: trailing data")
	}
	return nil
}
